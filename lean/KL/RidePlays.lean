-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RidePlays.lean: strategies under other names and one after the other; walks; which inputs the writers hash; laws. Cf. VCV-io (Copyright (c) 2024, 2025, 2026 Devon Tuma; Copyright (c) 2025, 2026 Quang Dao; Copyright (c) 2026 Oleksandr Vovkotrub; Copyright (c) 2026 VCVio Contributors; Apache-2.0) for a part. -/
import KL.RideMarks
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference
section
variable {Name Name' α β γ : Type}
def Strategy.rename (f : Name → Name') : Strategy Name α → Strategy Name' α
  | .done result => .done result
  | .message bytes next => .message bytes (next.rename f)
  | .oracle name shape leaves next => .oracle (f name) shape leaves (next.rename f)
  | .coins count next => .coins count fun values => (next values).rename f
  | .draw cells next => .draw cells fun values => (next values).rename f
  | .answer names places marked next => .answer (names.map f) places marked (next.rename f)
  | .work bits next => .work bits fun found => (next found).rename f
/-- One strategy after the other, in one transcript. -/
def Strategy.andThen : Strategy Name α → (α → Strategy Name β) → Strategy Name β
  | .done result, rest => rest result
  | .message bytes next, rest => .message bytes (next.andThen rest)
  | .oracle name shape leaves next, rest => .oracle name shape leaves (next.andThen rest)
  | .coins count next, rest => .coins count fun values => (next values).andThen rest
  | .draw cells next, rest => .draw cells fun values => (next values).andThen rest
  | .answer names places marked next, rest => .answer names places marked (next.andThen rest)
  | .work bits next, rest => .work bits fun found => (next found).andThen rest
/-- Rounds.run, which also gives the last state. -/
def Rounds.walk [DecidableEq Name] : Rounds Name α → Transcript → List (Name × TreeShape × Bytes) → Reading (α × Transcript)
  | .accept result, transcript, _ => pure (result, transcript)
  | .reject, _, _ => failure
  | .message length next, transcript, roots => do
    let message ← read length
    (next message).walk { transcript with pending := transcript.pending ++ message } roots
  | .oracle name shape next, transcript, roots => do
    let root ← read 32
    next.walk (← transcript.absorb "root" root) ((name, shape, root) :: roots)
  | .coins count next, transcript, roots => do
    let transcript ← transcript.flush
    let coins ← (List.range count).mapM fun i => (Cell.coin (transcript.counter + i)).value transcript.state
    (next coins).walk { transcript with counter := transcript.counter + count } roots
  | .draw cells next, transcript, roots => do
    let transcript ← transcript.flush
    let values ← cells.mapM fun cell => cell.value transcript.state
    (next values).walk (← transcript.absorb "drawn" []) roots
  | .query names places marked next, transcript, roots => do
    let answers ← names.mapM fun name =>
      match roots.lookup name with
      | some (shape, root) => shape.opening root places
      | none => failure
    (next answers).walk (← (if marked then transcript.absorb "open" [] else transcript.flush)) roots
  | .work bits next, transcript, roots => do
    let transcript ← transcript.flush
    let nonce ← read 8
    let test ← hash (tagged 44 (transcript.state ++ nonce))
    guard (number nonce < 2 ^ (bits + 9) ∧ number test % 2 ^ bits = 0)
    next.walk (← transcript.absorb "c" nonce) roots
/-- Strategy.run, which also gives the last state. -/
def Strategy.walk [DecidableEq Name] :
    Strategy Name α → Transcript → List (Name × Tree) → Bytes → DeterministicOracleAlgorithm (Bytes × α × Transcript)
  | .done result, transcript, _, file => pure (file, result, transcript)
  | .message bytes next, transcript, trees, file => next.walk { transcript with pending := transcript.pending ++ bytes } trees (file ++ bytes)
  | .oracle name shape leaves next, transcript, trees, file => do
    let tree ← shape.build leaves
    next.walk (← transcript.absorb "root" tree.root) ((name, tree) :: trees) (file ++ tree.root)
  | .coins count next, transcript, trees, file => do
    let transcript ← transcript.flush
    let coins ← (List.range count).mapM fun i => (Cell.coin (transcript.counter + i)).value transcript.state
    (next coins).walk { transcript with counter := transcript.counter + count } trees file
  | .draw cells next, transcript, trees, file => do
    let transcript ← transcript.flush
    let values ← cells.mapM fun cell => cell.value transcript.state
    (next values).walk (← transcript.absorb "drawn" []) trees file
  | .answer names places marked next, transcript, trees, file => do
    let openings := (names.filterMap (trees.lookup ·)).flatMap (·.opening places)
    next.walk (← (if marked then transcript.absorb "open" [] else transcript.flush)) trees (file ++ openings)
  | .work bits next, transcript, trees, file => do
    let transcript ← transcript.flush
    let found ← search bits transcript.state (2 ^ (bits + 9)) 0
    let nonce := littleEndian 8 (found.getD 0)
    let mark := if found = none ∧ file.length % 2 = 0 then [0] else []
    (next found.isSome).walk (← transcript.absorb "c" nonce) trees (file ++ nonce ++ mark)
def TreeShape.EvenAt (shape : TreeShape) (leaves : Leaves) : Prop := shape.rule = .whole → ∀ place < shape.leaves, Even (leaves place).2.length
def Strategy.EvenLeaves : Strategy Name α → Prop
  | .done _ => True
  | .message _ next | .answer _ _ _ next => next.EvenLeaves
  | .oracle _ shape leaves next => shape.EvenAt leaves ∧ next.EvenLeaves
  | .coins _ next | .draw _ next => ∀ coins, (next coins).EvenLeaves
  | .work _ next => ∀ found, (next found).EvenLeaves
def Move.rename (f : Name → Name') : Move Name → Move Name'
  | .message bytes => .message bytes
  | .oracle name shape => .oracle (f name) shape
  | .coins count => .coins count
  | .draw cells => .draw cells
  | .answer names places marked found => .answer (names.map f) places marked found
  | .work bits => .work bits
/-- The number of tosses among the moves. -/
def tossCount (moves : List (Move Name)) : ℕ := moves.countP fun | .coins _ | .draw _ => true | _ => false
theorem tossCount_append (a b : List (Move Name)) : tossCount (a ++ b) = tossCount a + tossCount b := List.countP_append ..
theorem tossCount_rename (f : Name → Name') (a : List (Move Name)) : tossCount (a.map (Move.rename f)) = tossCount a := by
  unfold tossCount
  rw [List.countP_map]
  exact List.countP_congr fun m _ => by cases m <;> simp [Move.rename]
section names
variable [DecidableEq Name] [DecidableEq Name'] {f : Name → Name'}
theorem lookup_cons_rename {V : Type} (inj : Function.Injective f) {l : List (Name × V)} {l' : List (Name' × V)} (same : ∀ a, l'.lookup (f a) = l.lookup a) (b : Name) (v : V) (a : Name) :
    ((f b, v) :: l').lookup (f a) = ((b, v) :: l).lookup a := by
  by_cases e : a = b
  · subst e; simp
  · rw [List.lookup_cons, List.lookup_cons, beq_eq_false_iff_ne.2 e, beq_eq_false_iff_ne.2 (inj.ne e), same]
theorem lookup_map_rename {V : Type} (inj : Function.Injective f) : ∀ (l : List (Name × V)) a, (l.map (Prod.map f id)).lookup (f a) = l.lookup a
  | [], _ => rfl
  | (b, v) :: l, a => lookup_cons_rename inj (lookup_map_rename inj l) b v a
theorem filterMap_rename {V : Type} {l : List (Name × V)} {l' : List (Name' × V)} (same : ∀ a, l'.lookup (f a) = l.lookup a) (names : List Name) :
    (names.map f).filterMap (l'.lookup ·) = names.filterMap (l.lookup ·) := by
  rw [List.filterMap_map]; exact List.filterMap_congr fun a _ => same a
/-- The end of a walk: the file, the result, the last state, the trees, and whether every search found its number. -/
structure Walked (Name α : Type) where
  file : Bytes
  result : α
  last : Transcript
  trees : List (Name × Tree)
  found : Bool
/-- Strategy.walk, which also gives the trees and says whether all searches succeeded. -/
def Strategy.walkAll : Strategy Name α → Transcript → List (Name × Tree) → Bytes → Bool → DeterministicOracleAlgorithm (Walked Name α)
  | .done result, transcript, trees, file, ok => pure ⟨file, result, transcript, trees, ok⟩
  | .message bytes next, transcript, trees, file, ok => next.walkAll { transcript with pending := transcript.pending ++ bytes } trees (file ++ bytes) ok
  | .oracle name shape leaves next, transcript, trees, file, ok => do
    let tree ← shape.build leaves
    next.walkAll (← transcript.absorb "root" tree.root) ((name, tree) :: trees) (file ++ tree.root) ok
  | .coins count next, transcript, trees, file, ok => do
    let transcript ← transcript.flush
    let coins ← (List.range count).mapM fun i => (Cell.coin (transcript.counter + i)).value transcript.state
    (next coins).walkAll { transcript with counter := transcript.counter + count } trees file ok
  | .draw cells next, transcript, trees, file, ok => do
    let transcript ← transcript.flush
    let values ← cells.mapM fun cell => cell.value transcript.state
    (next values).walkAll (← transcript.absorb "drawn" []) trees file ok
  | .answer names places marked next, transcript, trees, file, ok => do
    let openings := (names.filterMap (trees.lookup ·)).flatMap (·.opening places)
    next.walkAll (← (if marked then transcript.absorb "open" [] else transcript.flush)) trees (file ++ openings) ok
  | .work bits next, transcript, trees, file, ok => do
    let transcript ← transcript.flush
    let found ← search bits transcript.state (2 ^ (bits + 9)) 0
    let nonce := littleEndian 8 (found.getD 0)
    let mark := if found = none ∧ file.length % 2 = 0 then [0] else []
    (next found.isSome).walkAll (← transcript.absorb "c" nonce) trees (file ++ nonce ++ mark) (ok && found.isSome)
theorem Strategy.run_andThen (k : α → Strategy Name β) : ∀ (s : Strategy Name α) t trees file ok,
    (s.andThen k).run t trees file = s.walkAll t trees file ok >>= fun w => (k w.result).run w.last w.trees w.file := by
  intro s
  induction s with
  | done => intros; rfl
  | message _ _ ih => intro t a b c; exact ih ..
  | oracle _ _ _ _ ih | coins _ _ ih | draw _ _ ih | answer _ _ _ _ ih | work _ _ ih =>
    intro t a b c
    simp only [Strategy.andThen, Strategy.run, Strategy.walkAll, bind_assoc]
    repeat first | exact ih .. | refine bind_congr fun _ => ?_
theorem Strategy.walk_andThen (k : α → Strategy Name β) : ∀ (s : Strategy Name α) t trees file ok,
    (s.andThen k).walk t trees file = s.walkAll t trees file ok >>= fun w => (k w.result).walk w.last w.trees w.file := by
  intro s
  induction s with
  | done => intros; rfl
  | message _ _ ih => intro t a b c; exact ih ..
  | oracle _ _ _ _ ih | coins _ _ ih | draw _ _ ih | answer _ _ _ _ ih | work _ _ ih =>
    intro t a b c
    simp only [Strategy.andThen, Strategy.walk, Strategy.walkAll, bind_assoc]
    repeat first | exact ih .. | refine bind_congr fun _ => ?_
theorem Strategy.andThen_done : ∀ s : Strategy Name α, s.andThen .done = s := by
  intro s; induction s <;> simp [Strategy.andThen, *]
theorem Strategy.walk_eq (s : Strategy Name α) (t trees file ok) : s.walk t trees file = s.walkAll t trees file ok >>= fun w => pure (w.file, w.result, w.last) := by
  conv_lhs => rw [← s.andThen_done]
  exact Strategy.walk_andThen _ s t trees file ok
theorem Strategy.run_eq (s : Strategy Name α) (t trees file ok) : s.run t trees file = s.walkAll t trees file ok >>= fun w => pure (w.file, w.result) := by
  conv_lhs => rw [← s.andThen_done]
  exact Strategy.run_andThen _ s t trees file ok
theorem Strategy.run_eq_walk (s : Strategy Name α) (t trees file) : s.run t trees file = s.walk t trees file >>= fun w => pure (w.1, w.2.1) := by
  rw [s.run_eq t trees file true, s.walk_eq t trees file true, bind_assoc]; rfl
/-! ## Plays -/
theorem Strategy.play_andThen (τ : Tosses) (given : Oracles Name) (k : α → Strategy Name β) : ∀ (s : Strategy Name α) moves sent,
    (s.andThen k).play τ given moves sent = (k (s.play τ given moves sent).result).play τ given (s.play τ given moves sent).moves (s.play τ given moves sent).sent := by
  intro s
  induction s with
  | done => intros; rfl
  | message _ _ ih | oracle _ _ _ _ ih | coins _ _ ih | draw _ _ ih | answer _ _ _ _ ih | work _ _ ih => intro a b; exact ih ..
/-- The tosses from a number on. -/
def Tosses.from (τ : Tosses) (k : ℕ) : Tosses := fun i => τ (k + i)
theorem values_from (τ : Tosses) (pre : List (Move Name')) (moves : List (Move Name)) (count : ℕ) :
    Strategy.play.values τ (pre ++ moves.map (Move.rename f)) count = Strategy.play.values (τ.from (tossCount pre)) moves count := by
  have := tossCount_append pre (moves.map (Move.rename f))
  rw [tossCount_rename] at this
  unfold Strategy.play.values
  exact List.map_congr_left fun i _ => congrArg (fun k => digestBytes (τ k i)) this
/-- **A renamed strategy behind earlier moves** plays as it does alone, at the later tosses. -/
theorem Strategy.play_rename (inj : Function.Injective f) (τ : Tosses) {given : Oracles Name} {given' before : Oracles Name'} (pre : List (Move Name'))
    (same : ∀ a, (before.reverse ++ given').lookup (f a) = given.lookup a) : ∀ (s : Strategy Name α) moves sent,
    (s.rename f).play τ given' (pre ++ moves.map (Move.rename f)) (before ++ sent.map (Prod.map f id)) =
      ⟨pre ++ (s.play (τ.from (tossCount pre)) given moves sent).moves.map (Move.rename f), (s.play (τ.from (tossCount pre)) given moves sent).result,
        before ++ (s.play (τ.from (tossCount pre)) given moves sent).sent.map (Prod.map f id)⟩ := by
  intro s
  induction s with
  | done => intros; rfl
  | message b _ ih => intro m s; have := ih (m ++ [.message b]) s; rw [List.map_append, ← List.append_assoc] at this; exact this
  | oracle n sh l _ ih =>
    intro m s; have := ih (m ++ [.oracle n sh]) (s ++ [(n, sh, l)]); rw [List.map_append, List.map_append, ← List.append_assoc, ← List.append_assoc] at this; exact this
  | coins c _ ih =>
    intro m s; have := ih (Strategy.play.values (τ.from (tossCount pre)) m c) (m ++ [.coins c]) s
    rw [List.map_append, ← List.append_assoc] at this
    simp only [Strategy.rename, Strategy.play, values_from]; exact this
  | draw c _ ih =>
    intro m s; have := ih (Strategy.play.values (τ.from (tossCount pre)) m c.length) (m ++ [.draw c]) s
    rw [List.map_append, ← List.append_assoc] at this
    simp only [Strategy.rename, Strategy.play, values_from]; exact this
  | answer names pl mk _ ih =>
    intro m s
    have look : ∀ a, ((before ++ s.map (Prod.map f id)).reverse ++ given').lookup (f a) = (s.reverse ++ given).lookup a := fun a => by
      rw [List.reverse_append, List.append_assoc, List.lookup_append, ← List.map_reverse, lookup_map_rename inj, same, List.lookup_append]
    simp only [Strategy.rename, Strategy.play, filterMap_rename look]
    have := ih (m ++ [.answer names pl mk ((names.filterMap ((s.reverse ++ given).lookup ·)).map fun oracle => pl.map fun place => (oracle.2 place).2)]) s
    rw [List.map_append, ← List.append_assoc] at this; exact this
  | work b _ ih => intro m s; have := ih true (m ++ [.work b]) s; rw [List.map_append, ← List.append_assoc] at this; exact this
theorem Strategy.regular_andThen (inj : Function.Injective f) (k : α → Strategy Name' β) : ∀ (s : Strategy Name α) trees (wide : List (Name' × TreeShape)) taken,
    s.Regular trees taken → (∀ a, wide.lookup (f a) = trees.lookup a) →
    (∀ result wide' taken', (∀ b, (∀ a, b ≠ f a) ∨ wide.lookup b ≠ none → wide'.lookup b = wide.lookup b) → (k result).Regular wide' taken') →
    ((s.rename f).andThen k).Regular wide taken := by
  intro s
  induction s with
  | done => intro _ _ _ _ _ h; exact h _ _ _ fun _ _ => rfl
  | message _ _ ih => intro _ _ _ r same h; exact ih _ _ _ r same h
  | oracle n sh _ _ ih =>
    intro trees wide _ r same h
    refine ⟨(same n).trans r.1, r.2.1, ih _ _ _ r.2.2 (lookup_cons_rename inj same n sh) fun x w t keep => h x w t fun b hb => ?_⟩
    have ne : b ≠ f n := hb.elim (· n) fun q e => q (e ▸ (same n).trans r.1)
    have e : ((f n, sh) :: wide).lookup b = wide.lookup b := by rw [List.lookup_cons, beq_eq_false_iff_ne.2 ne]
    rw [keep b (hb.imp id fun q => e ▸ q), e]
  | coins _ _ ih => intro _ _ _ r same h; exact ⟨r.1, fun v c => ih v _ _ _ (r.2 v c) same h⟩
  | draw _ _ ih => intro _ _ _ r same h; exact ⟨r.1, r.2.1, fun v c => ih v _ _ _ (r.2.2 v c) same h⟩
  | answer _ _ _ _ ih =>
    intro _ _ _ r same h
    refine ⟨fun n m => ?_, ih _ _ _ r.2 same h⟩
    obtain ⟨a, m', rfl⟩ := List.mem_map.1 m
    rw [same]; exact r.1 a m'
  | work _ _ ih => intro _ _ _ r same h; exact ⟨r.1, ih true _ _ _ r.2 same h⟩
end names
/-- The mean, over uniform coins, of a function of the result. -/
def Strategy.meanOf (g : α → ℝ≥0∞) : Strategy Name α → ℝ≥0∞
  | .done result => g result
  | .message _ next | .oracle _ _ _ next | .answer _ _ _ next => next.meanOf g
  | .coins count next => mean (List.range count) fun values => (next values).meanOf g
  | .draw cells next => mean cells fun values => (next values).meanOf g
  | .work _ next => (next true).meanOf g
theorem Strategy.dropped_eq (s : Strategy Name (α × Bool)) : s.dropped = s.meanOf fun r => if r.2 then 0 else 1 := by
  induction s <;> simp_all [Strategy.dropped, Strategy.meanOf]
theorem Strategy.meanOf_rename (f : Name → Name') (g : α → ℝ≥0∞) (s : Strategy Name α) : (s.rename f).meanOf g = s.meanOf g := by
  induction s <;> simp_all [Strategy.rename, Strategy.meanOf]
theorem Strategy.meanOf_andThen (g : β → ℝ≥0∞) (k : α → Strategy Name β) (s : Strategy Name α) : (s.andThen k).meanOf g = s.meanOf fun a => (k a).meanOf g := by
  induction s <;> simp_all [Strategy.andThen, Strategy.meanOf]
theorem mean_add' {Label : Type} (names : List Label) (a b : List Bytes → ℝ≥0∞) : mean names (fun v => a v + b v) = mean names a + mean names b := by
  simp only [mean, mul_add, ENNReal.tsum_add]
theorem mean_const' {Label : Type} (names : List Label) (c : ℝ≥0∞) : mean names (fun _ => c) = c := by
  simp only [mean, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem mean_tsum {Label Ω : Type} (names : List Label) (p : Ω → ℝ≥0∞) (a : Ω → List Bytes → ℝ≥0∞) : ∑' ω, p ω * mean names (a ω) = mean names fun v => ∑' ω, p ω * a ω v := by
  simp only [mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm ..
theorem Strategy.meanOf_add (g g' : α → ℝ≥0∞) (s : Strategy Name α) : s.meanOf (fun a => g a + g' a) = s.meanOf g + s.meanOf g' := by
  induction s <;> simp_all [Strategy.meanOf, mean_add']
theorem Strategy.meanOf_const (c : ℝ≥0∞) (s : Strategy Name α) : s.meanOf (fun _ => c) = c := by
  induction s <;> simp_all [Strategy.meanOf, mean_const']
theorem Strategy.meanOf_tsum {Ω : Type} (p : Ω → ℝ≥0∞) (g : Ω → α → ℝ≥0∞) (s : Strategy Name α) : ∑' ω, p ω * s.meanOf (g ω) = s.meanOf fun a => ∑' ω, p ω * g ω a := by
  induction s <;> simp_all [Strategy.meanOf, mean_tsum]
end
attribute [-simp] evaluate_hash
section
open Ride
variable {Name α β : Type} [DecidableEq Name] (h : Hash)
theorem Strategy.evaluate_run (s : Strategy Name α) (t trees file) :
    (s.run t trees file).evaluate h = (((s.walk t trees file).evaluate h).1, ((s.walk t trees file).evaluate h).2.1) := by
  rw [s.run_eq_walk, evaluate_bind, evaluate_pure]
theorem Rounds.run_eq_walk (r : Rounds Name α) : ∀ t roots, r.run t roots = (r.walk t roots >>= fun x => pure x.1) := by
  have fail {γ δ : Type} (f : γ → Reading δ) : (failure >>= f : Reading δ) = failure := rfl
  induction r with
  | accept => exact fun _ _ => rfl
  | reject => exact fun _ _ => rfl
  | oracle _ _ _ ih | work _ _ ih => intro _ _; simp only [Rounds.run, Rounds.walk, bind_assoc, ih]
  | message _ _ ih | coins _ _ ih | draw _ _ ih => intro _ _; simp only [Rounds.run, Rounds.walk, bind_assoc, ih]
  | query _ _ marked _ ih => intro _ _; cases marked <;> simp only [Rounds.run, Rounds.walk, bind_assoc, ih, Bool.false_eq_true, reduceIte] <;> rfl
/-- The file so far stays in front, and where it has even length or no search fails it is not read. -/
theorem Rounds.Accepts.walk_after {dropped : β → Prop} {agree : β → α → Prop} {rounds : Rounds Name α} {strategy : Strategy Name β}
    {oracles : List (Name × TreeShape × Leaves)} (accepts : rounds.Accepts dropped agree strategy oracles) (transcript : Transcript) :
    (∀ file, dropped ((strategy.walk transcript (treesOf h oracles) file).evaluate h).2.1) ∨ ∃ outcome more result last, agree result outcome ∧
      (∀ file, (strategy.walk transcript (treesOf h oracles) file).evaluate h = (file ++ more, result, last)) ∧
      ∀ rest, Reading.at h (rounds.walk transcript (rootsOf h oracles)) (more ++ rest) = some ((outcome, last), rest) := by
  have drop {s : Strategy Name β} (always : s.Always dropped) (t trees file) : dropped ((s.walk t trees file).evaluate h).2.1 := by
    have := always.run h t trees file
    rwa [Strategy.evaluate_run] at this
  induction strategy generalizing rounds oracles transcript with
  | done result =>
    unfold Rounds.Accepts at accepts
    obtain always | ⟨outcome, rfl, a⟩ := accepts
    · exact .inl fun _ => always
    · exact .inr ⟨outcome, [], result, transcript, a, fun _ => by rw [List.append_nil]; rfl, fun _ => rfl⟩
  | message bytes next ih =>
    unfold Rounds.Accepts at accepts
    obtain always | ⟨more, rfl, a⟩ := accepts
    · exact .inl (drop always _ _)
    · simp only [Strategy.walk, Rounds.walk, Reading.at_bind]
      refine (ih a _).imp (fun d _ => d _) fun ⟨outcome, w, result, last, b, e, r⟩ => ⟨outcome, bytes ++ w, result, last, b, fun _ => by rw [e, List.append_assoc], fun rest => ?_⟩
      simp only [List.append_assoc, Reading.at_read_append h rfl, Option.bind_some]
      exact r _
  | oracle name shape leaves next ih =>
    unfold Rounds.Accepts at accepts
    obtain always | ⟨more, rfl, a⟩ := accepts
    · exact .inl (drop always _ _)
    · simp only [Strategy.walk, Rounds.walk, Reading.at_bind, evaluate_bind]
      refine (ih a _).imp (fun d _ => d _) fun ⟨outcome, w, result, last, b, e, r⟩ => ⟨outcome, _ ++ w, result, last, b, fun _ => (e _).trans (by rw [List.append_assoc]), fun rest => ?_⟩
      simp only [List.append_assoc, Reading.at_read_append h (shape.length_root h leaves), Option.bind_some, Reading.at_liftM, Reading.at_monadLift]
      exact r _
  | coins count next ih =>
    unfold Rounds.Accepts at accepts
    obtain always | ⟨more, rfl, a⟩ := accepts
    · exact .inl (drop always _ _)
    · simp only [Strategy.walk, Rounds.walk, Reading.at_bind, evaluate_bind, Option.bind_some, Reading.at_liftM, Reading.at_monadLift, evaluate_mapM, Reading.at_mapM_lift]
      exact ih _ (a _ (coins_range h _ _ count)) _
  | draw cells next ih =>
    unfold Rounds.Accepts at accepts
    obtain always | ⟨more, rfl, a⟩ := accepts
    · exact .inl (drop always _ _)
    · simp only [Strategy.walk, Rounds.walk, Reading.at_bind, evaluate_bind, Option.bind_some, Reading.at_liftM, Reading.at_monadLift, evaluate_mapM, Reading.at_mapM_lift]
      exact ih _ (a _ (coins_values h _ id cells)) _
  | answer names places marked next ih =>
    unfold Rounds.Accepts at accepts
    obtain always | ⟨more, opened, rfl, found, fits, a⟩ := accepts
    · exact .inl (drop always _ _)
    · simp only [Strategy.walk, Rounds.walk, Reading.at_bind, evaluate_bind]
      refine (ih a _).imp (fun d _ => d _) fun ⟨outcome, w, result, last, b, e, r⟩ => ⟨outcome, _ ++ w, result, last, b, fun _ => (e _).trans (by rw [List.append_assoc]), fun rest => ?_⟩
      simp only [List.append_assoc]
      erw [openings_read h found fits]
      cases marked <;> simp only [Option.bind_some, Reading.at_liftM, Bool.false_eq_true, reduceIte] <;> exact r _
  | work bits next ih =>
    unfold Rounds.Accepts at accepts
    obtain always | ⟨more, rfl, few, a, miss⟩ := accepts
    · exact .inl (drop always _ _)
    · simp only [Strategy.walk, Rounds.walk, Reading.at_bind, evaluate_bind, Reading.at_liftM, Option.bind_some]
      generalize transcript.flush.evaluate h = t
      cases e : (search bits t.state (2 ^ (bits + 9)) 0).evaluate h with
      | none => exact .inl fun _ => drop miss _ _ _
      | some v =>
        obtain ⟨lt, ps⟩ := search_some h _ e
        have nb : number (littleEndian 8 v) = v := by
          rw [number_eq, littleEndian_eq, HashCore.ofLE_le]
          exact Nat.mod_eq_of_lt (lt.trans_le ((Nat.zero_add _).le.trans
            ((Nat.pow_le_pow_right two_pos (by omega : bits + 9 ≤ 64)).trans (by norm_num))))
        simp only [Option.getD_some, Option.isSome_some, reduceCtorEq, false_and, if_false, List.append_nil]
        refine (ih true a _).imp (fun d _ => d _) fun ⟨outcome, w, result, last, b, e, r⟩ => ⟨outcome, _ ++ w, result, last, b, fun _ => (e _).trans (by rw [List.append_assoc]), fun rest => ?_⟩
        simp only [List.append_assoc, Reading.at_read_append h (show (littleEndian 8 v).length = 8 by simp [littleEndian]), Option.bind_some, Reading.at_bind,
          Reading.at_liftM, Reading.at_guard, nb]
        rw [if_pos ⟨by omega, ps⟩]
        exact r _
end
namespace Ride
section
variable (h : Hash)
theorem asking_lift {γ δ : Type} (input) (x : DeterministicOracleAlgorithm γ) (f : γ → Marked δ) (i) : (liftM x >>= f : Marked δ).asking input i = x >>= fun a => (f a).asking input i := by
  show ((Marked.lift x).bind f).asking input i = x.bind _
  induction x with
  | done => rfl
  | query q k ih => exact congrArg (DeterministicOracleAlgorithm.query q) (funext ih)
theorem given_lift {γ δ : Type} (labels) (x : DeterministicOracleAlgorithm γ) (f : γ → Marked δ) (i) : (liftM x >>= f : Marked δ).given labels i = x >>= fun a => (f a).given labels i := by
  show ((Marked.lift x).bind f).given labels i = x.bind _
  induction x with
  | done => rfl
  | query q k ih => exact congrArg (DeterministicOracleAlgorithm.query q) (funext ih)
theorem asking_pure {γ : Type} (input) (a : γ) (i) : (pure a : Marked γ).asking input i = pure (a, []) := rfl
theorem given_pure {γ : Type} (labels) (a : γ) (i) : (pure a : Marked γ).given labels i = pure (a, []) := rfl
theorem asking_state {δ : Type} (input) (m : Mark) (f : Transcript → Marked δ) (i) :
    (newState m >>= f).asking input i = .query (input i m) fun d => (f { state := digestBytes d }).asking input (i + 1) >>= fun rest => pure (rest.1, m :: rest.2) := rfl
theorem given_state {δ : Type} (labels) (m : Mark) (f : Transcript → Marked δ) (i) :
    (newState m >>= f).given labels i = ((f { state := digestBytes (labels i) }).given labels (i + 1) >>= fun rest => pure (rest.1, m :: rest.2)) := rfl
theorem asking_bind {γ δ : Type} (input) (p : Marked γ) (f : γ → Marked δ) : ∀ i,
    (p >>= f).asking input i = p.asking input i >>= fun a => (f a.1).asking input (i + a.2.length) >>= fun b => pure (b.1, a.2 ++ b.2) := by
  show ∀ i, (p.bind f).asking input i = _
  induction p with
  | done a => intro i; show _ = (f a).asking input i >>= fun b => pure (b.1, b.2); simp; rfl
  | query q k ih => exact fun i => congrArg (DeterministicOracleAlgorithm.query q) (funext fun d => ih d i)
  | mark m k ih =>
    refine fun i => congrArg (DeterministicOracleAlgorithm.query _) (funext fun d => ?_)
    show (((k d).bind f).asking input (i + 1) >>= fun rest => pure (rest.1, m :: rest.2)) = ((k d).asking input (i + 1) >>= fun rest => pure (rest.1, m :: rest.2)) >>= _
    rw [ih]
    simp only [bind_assoc, pure_bind, List.length_cons, List.cons_append, Nat.add_assoc, Nat.add_comm 1]
theorem given_bind {γ δ : Type} (labels) (p : Marked γ) (f : γ → Marked δ) : ∀ i,
    (p >>= f).given labels i = p.given labels i >>= fun a => (f a.1).given labels (i + a.2.length) >>= fun b => pure (b.1, a.2 ++ b.2) := by
  show ∀ i, (p.bind f).given labels i = _
  induction p with
  | done a => intro i; show _ = (f a).given labels i >>= fun b => pure (b.1, b.2); simp; rfl
  | query q k ih => exact fun i => congrArg (DeterministicOracleAlgorithm.query q) (funext fun d => ih d i)
  | mark m k ih =>
    intro i
    show (((k _).bind f).given labels (i + 1) >>= fun rest => pure (rest.1, m :: rest.2)) = ((k _).given labels (i + 1) >>= fun rest => pure (rest.1, m :: rest.2)) >>= _
    rw [ih]
    simp only [bind_assoc, pure_bind, List.length_cons, List.cons_append, Nat.add_assoc, Nat.add_comm 1]
theorem evaluate_query {γ : Type} (x : BitString) (k : Digest → DeterministicOracleAlgorithm γ) : (DeterministicOracleAlgorithm.query x k).evaluate h = (k (h x)).evaluate h := rfl
theorem evaluate_chain' (state : Bytes) (label : String) (data : Bytes) : (chain state label data).evaluate h = { state := digestBytes (h (chainInput state label data)) } := rfl
end
section
variable {Name Name' Secret α β γ : Type} [DecidableEq Name] [DecidableEq Name'] (h : Hash)
omit [DecidableEq Name] [DecidableEq Name'] in
theorem always_then {f : Name → Name'} {p : β → Prop} {q : γ → Prop} {k : β → Strategy Name' γ} (next : ∀ r, p r → (k r).Always q) :
    ∀ {s : Strategy Name β}, s.Always p → ((s.rename f).andThen k).Always q := by
  intro s
  induction s with
  | done => exact next _
  | message _ _ ih | oracle _ _ _ _ ih | answer _ _ _ _ ih => exact ih
  | coins _ _ ih | draw _ _ ih => exact fun a c hc => ih c (a c hc)
  | work _ _ ih => exact fun a c => ih c (a c)
omit [DecidableEq Name] in
theorem always_then' {q : γ → Prop} {k : β → Strategy Name γ} (next : ∀ r, (k r).Always q) : ∀ s : Strategy Name β, (s.andThen k).Always q := by
  intro s
  induction s with
  | done => exact next _
  | message _ _ ih | oracle _ _ _ _ ih | answer _ _ _ _ ih => exact ih
  | coins _ _ ih | draw _ _ ih => exact fun c _ => ih c
  | work _ _ ih => exact fun c => ih c
theorem always_walk {p : β → Prop} {s : Strategy Name β} (always : s.Always p) (t trees file) : p ((s.walk t trees file).evaluate h).2.1 := by
  have := always.run h t trees file
  rwa [Strategy.evaluate_run] at this
theorem flush_pending (t : Transcript) (some : t.pending ≠ []) : t.flush.evaluate h = { state := digestBytes (h (chainInput t.state "m" t.pending)) } := by
  rw [Transcript.flush, if_neg some]; rfl
theorem absorb_pending (t : Transcript) (label data) : ((t.absorb label data).evaluate h).pending = [] := by
  rw [Transcript.absorb, evaluate_bind]; rfl
theorem lookup_past {V : Type} {a : Name'} {l : List (Name' × V)} : ∀ {sent : List (Name' × V)}, (∀ e ∈ sent, e.1 ≠ a) → (sent ++ l).lookup a = l.lookup a
  | [], _ => rfl
  | e :: sent, new => by
    rw [List.cons_append, List.lookup_cons, beq_eq_false_iff_ne.2 (new e List.mem_cons_self).symm]
    exact lookup_past fun x m => new x (List.mem_cons_of_mem _ m)
end
section
open HashCore
def innerLabels : List String := ["m", "root", "drawn", "open", "c"]
variable {Name Secret Weights Safeguard Verdict α β : Type} {h : Hash} {ok : BitString → Prop}
/-- Every input that is hashed has the property. -/
def Only (h : Hash) (ok : BitString → Prop) (x : DeterministicOracleAlgorithm α) : Prop := ∀ y ∈ x.inputs h, ok y
theorem only_pure (a : α) : Only h ok (pure a) := nofun
theorem only_bind {x : DeterministicOracleAlgorithm α} {f : α → DeterministicOracleAlgorithm β} : Only h ok (x >>= f) ↔ Only h ok x ∧ Only h ok (f (x.evaluate h)) := by
  have e : (x >>= f).inputs h = x.inputs h ++ (f (x.evaluate h)).inputs h := by
    show (x.bind f).inputs h = _
    induction x with
    | done => rfl
    | query i k ih => exact congrArg (i :: ·) (ih _)
  simp only [Only, e, List.forall_mem_append]
theorem Only.bind {x : DeterministicOracleAlgorithm α} {f : α → DeterministicOracleAlgorithm β} (a : Only h ok x) (b : Only h ok (f (x.evaluate h))) : Only h ok (x >>= f) := only_bind.2 ⟨a, b⟩
theorem only_mapM {f : α → DeterministicOracleAlgorithm β} : ∀ {l : List α}, (∀ a ∈ l, Only h ok (f a)) → Only h ok (l.mapM f)
  | [], _ => only_pure _
  | a :: l, all => by
    rw [List.mapM_cons]
    exact (all a List.mem_cons_self).bind ((only_mapM fun x m => all x (List.mem_cons_of_mem _ m)).bind (only_pure _))
theorem only_hash {x : Bytes} (yes : ok (bitsOfBytes x)) : Only h ok (hash x) := fun _ m => List.mem_singleton.1 m ▸ yes
/-- A label whose letters and length fit their bytes. -/
def Fit (label : String) : Prop := label.length < 2 ^ 32 ∧ ∀ letter ∈ label.toList, letter.toNat < 256
theorem chainInput_inj {s s' d d' : Bytes} {l l' : String} (ls : s.length = 32) (ls' : s'.length = 32) (f : Fit l) (f' : Fit l') (e : chainInput s l d = chainInput s' l' d') : s = s' ∧ l = l' ∧ d = d' := by
  have e := (HashCore.Hide.Twin2.tagged_use (by norm_num) (by norm_num) (bitsOfBytes_injective e)).2
  simp only [List.append_assoc] at e
  obtain ⟨a, e⟩ := List.append_inj e (ls.trans ls'.symm)
  obtain ⟨b, e⟩ := List.append_inj e (by simp [littleEndian])
  have len : l.toList.length = l'.toList.length := by
    rw [List.length_map, List.length_map] at b
    exact HashCore.le_inj (k := 4) (by simpa [String.length_toList] using f.1) (by simpa [String.length_toList] using f'.1) b
  obtain ⟨c, e⟩ := List.append_inj e (by simpa using len)
  refine ⟨a, String.toList_inj.1 (List.ext_getElem len fun i p q => ?_), e⟩
  have := congrArg (·[i]?) c
  simp only [List.getElem?_map, List.getElem?_eq_getElem p, List.getElem?_eq_getElem q, Option.map_some, Option.some.injEq] at this
  have x := f.2 _ (List.getElem_mem p)
  have y := f'.2 _ (List.getElem_mem q)
  have := congrArg UInt8.toNat this
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat'] at this
  exact Char.toNat_inj.1 (by omega)
/-- The property holds at inputs of even length, at other uses, and at the steps within a transcript. -/
structure Lets (ok : BitString → Prop) : Prop where
  even : ∀ b : Bytes, Even b.length → ok (bitsOfBytes b)
  use : ∀ u < 128, u ≠ 2 → ∀ x, ok (bitsOfBytes (tagged u x))
  inner : ∀ state : Bytes, state.length = 32 → ∀ label ∈ innerLabels, ∀ data, ok (chainInput state label data)
variable (lets : Lets ok)
include lets
theorem only_tagged (u : ℕ) (x : Bytes) (small : u < 128 := by decide) (other : u ≠ 2 := by decide) : Only h ok (hash (tagged u x)) := only_hash (lets.use u small other x)
omit lets in
theorem even_flatten : ∀ {l : List Bytes}, (∀ d ∈ l, d.length = 32) → Even l.flatten.length
  | [], _ => by simp
  | d :: l, all => by
    rw [List.flatten_cons, List.length_append, all d List.mem_cons_self]
    exact Even.add (by decide) (even_flatten fun d m => all d (List.mem_cons_of_mem _ m))
theorem only_leaf (rule : LeafRule) (place : ℕ) (salt content : Bytes) (even : rule = .whole → Even content.length) : Only h ok (rule.hash place salt content) := by
  cases rule with
  | salted tree padded => exact only_tagged lets 1 _
  | whole => exact only_hash (lets.even _ (even rfl))
  | parts count =>
    refine (only_mapM fun i _ => only_hash ?_).bind (only_hash ?_)
    · split
      · next e => exact lets.even _ (by rw [e]; decide)
      · exact lets.use 16 (by decide) (by decide) _
    · split
      · exact lets.even _ (even_flatten (by simp))
      · exact lets.use 18 (by decide) (by decide) _
theorem only_levelAbove : ∀ l : List Bytes, (∀ d ∈ l, d.length = 32) → Only h ok (levelAbove l)
  | [], _ | [_], _ => only_pure _
  | a :: b :: l, all => (only_hash (lets.even _ (by rw [List.length_append, all a (by simp), all b (by simp)]; decide))).bind
    ((only_levelAbove l fun d m => all d (by simp [m])).bind (only_pure _))
theorem only_levelsAbove : ∀ (k : ℕ) (l : List Bytes), (∀ d ∈ l, d.length = 32) → Only h ok (levelsAbove k l)
  | 0, _, _ => only_pure _
  | k + 1, l, all => (only_levelAbove lets l all).bind ((only_levelsAbove k _ ((levelAbove_facts h l).2.1 all)).bind (only_pure _))
theorem only_fours : ∀ l : List Bytes, (∀ d ∈ l, d.length = 32) → Only h ok (levelOfFours l)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => only_pure _
  | a :: b :: c :: d :: l, all => (only_hash (lets.even _ (by simp only [List.length_append, all a (by simp), all b (by simp), all c (by simp), all d (by simp)]; decide))).bind
    ((only_fours l fun d m => all d (by simp [m])).bind (only_pure _))
theorem only_build {shape : TreeShape} {leaves : Leaves} (even : shape.EvenAt leaves) : Only h ok (shape.build leaves) := by
  refine (only_mapM fun place m => only_leaf lets _ _ _ _ fun e => even e place (List.mem_range.1 m)).bind ?_
  have long : ∀ d ∈ ((List.range shape.leaves).mapM fun place => shape.rule.hash place (leaves place).1 (leaves place).2).evaluate h, d.length = 32 := by simp [length_leafHash]
  dsimp only
  split
  · exact (only_fours lets _ long).bind ((only_levelsAbove lets _ _ (levelOfFours_facts h _).2.1).bind (only_pure _))
  · exact (only_levelsAbove lets _ _ long).bind (only_pure _)
omit lets in
theorem only_chain {state label data} (yes : ok (chainInput state label data)) : Only h ok (chain state label data) ∧ ((chain state label data).evaluate h).state.length = 32 :=
  ⟨(only_hash yes).bind (only_pure _), length_digestBytes _⟩
theorem only_flush {t : Transcript} (l : t.state.length = 32) : Only h ok t.flush ∧ (t.flush.evaluate h).state.length = 32 := by
  unfold Transcript.flush
  split
  exacts [⟨only_pure _, l⟩, only_chain (lets.inner _ l _ (by decide) _)]
theorem only_absorb {t : Transcript} (l : t.state.length = 32) (label data) (inner : label ∈ innerLabels := by decide) : Only h ok (t.absorb label data) ∧ ((t.absorb label data).evaluate h).state.length = 32 :=
  have a := only_flush (h := h) lets l
  have b := only_chain (h := h) (lets.inner _ a.2 label inner data)
  ⟨a.1.bind b.1, by rw [Transcript.absorb, evaluate_bind]; exact b.2⟩
theorem only_value (state : Bytes) : ∀ cell : Cell, Only h ok (cell.value state)
  | .coin _ => only_tagged lets 3 _
  | .place _ => only_tagged lets 8 _
  | .bits _ _ => only_tagged lets 12 _
theorem only_search (bits : ℕ) (state : Bytes) : ∀ tries first, Only h ok (search bits state tries first)
  | 0, _ => only_pure _
  | tries + 1, first => (only_tagged lets 44 _).bind (by
    split
    exacts [only_pure _, only_search bits state tries _])
theorem only_walk [DecidableEq Name] (s : Strategy Name α) : s.EvenLeaves → ∀ (t : Transcript) trees file, t.state.length = 32 →
    Only h ok (s.walk t trees file) ∧ ((s.walk t trees file).evaluate h).2.2.state.length = 32 := by
  induction s with
  | done => exact fun _ _ _ _ l => ⟨only_pure _, l⟩
  | message _ _ ih => exact fun e _ _ _ l => ih e _ _ _ l
  | oracle _ _ _ _ ih =>
    intro e t _ _ l
    simp only [Strategy.walk, only_bind, evaluate_bind, and_assoc]
    exact ⟨only_build lets e.1, (only_absorb lets l _ _).1, ih e.2 _ _ _ (only_absorb lets l _ _).2⟩
  | coins _ _ ih =>
    intro e t _ _ l
    simp only [Strategy.walk, only_bind, evaluate_bind, and_assoc]
    exact ⟨(only_flush lets l).1, only_mapM fun _ _ => only_value lets _ _, ih _ (e _) _ _ _ (only_flush lets l).2⟩
  | draw _ _ ih =>
    intro e t _ _ l
    simp only [Strategy.walk, only_bind, evaluate_bind, and_assoc]
    have a := only_absorb (h := h) lets (only_flush (h := h) lets l).2 "drawn" []
    exact ⟨(only_flush lets l).1, only_mapM fun _ _ => only_value lets _ _, a.1, ih _ (e _) _ _ _ a.2⟩
  | answer _ _ marked _ ih =>
    intro e t _ _ l
    simp only [Strategy.walk, only_bind, evaluate_bind, and_assoc]
    cases marked
    · exact ⟨(only_flush lets l).1, ih e _ _ _ (only_flush lets l).2⟩
    · exact ⟨(only_absorb lets l "open" []).1, ih e _ _ _ (only_absorb lets l "open" []).2⟩
  | work _ _ ih =>
    intro e t _ _ l
    simp only [Strategy.walk, only_bind, evaluate_bind, and_assoc]
    have a := fun d => only_absorb (h := h) lets (only_flush (h := h) lets l).2 "c" d
    exact ⟨(only_flush lets l).1, only_search lets _ _ _ _, (a _).1, ih _ (e _) _ _ _ (a _).2⟩
end
section
open Twin
open FlashProve.Iop.Proof (dominated_map)
variable {Ω Ω' X Y V W A B : Type}
theorem dominated_bind {p : PMF A} {kept : A → Prop} {v : A → X} {S : PMF X} (h : Dominated p kept v S) {q : A → PMF B} {kept' : B → Prop} {w : B → Y} {L : X → PMF Y}
    (yes : ∀ a, kept a → Dominated (q a) kept' w (L (v a))) (no : ∀ a, ∀ b ∈ (q a).support, kept' b → kept a) : Dominated (p.bind q) kept' w (S.bind L) := fun y => by
  rw [eventProbability, PMF.toOuterMeasure_bind_apply, PMF.bind_apply]
  calc ∑' a, p a * (q a).toOuterMeasure {b | kept' b ∧ w b = y}
      ≤ ∑' a, ∑' x, {a | kept a ∧ v a = x}.indicator p a * L x y := ENNReal.tsum_le_tsum fun a => by
        by_cases k : kept a
        · refine le_trans ?_ (ENNReal.le_tsum (v a))
          rw [Set.indicator_of_mem (show a ∈ {x | kept x ∧ v x = v a} from ⟨k, rfl⟩)]
          exact mul_le_mul_right (yes a k y) _
        · rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun b m c => k (no a b m c.1)), mul_zero]
          exact zero_le
    _ = ∑' x, eventProbability p {a | kept a ∧ v a = x} * L x y := by
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun x => by rw [ENNReal.tsum_mul_right, eventProbability, PMF.toOuterMeasure_apply]
    _ ≤ _ := ENNReal.tsum_le_tsum fun x => mul_le_mul_left (h x) _
theorem dominated_push {p : PMF A} {f : A → B} {kept : B → Prop} {w : B → Y} {S : PMF Y} : Dominated (p.map f) kept w S ↔ Dominated p (kept ∘ f) (w ∘ f) S :=
  forall_congr' fun y => by rw [eventProbability, PMF.toOuterMeasure_map_apply]; rfl
theorem mem_both {p : PMF X} {q : PMF Y} {z : X × Y} (m : z ∈ (both p q).support) : z.1 ∈ p.support ∧ z.2 ∈ q.support := by
  obtain ⟨a, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨b, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exact ⟨u, v⟩
theorem dominated_both {p : PMF X} {q : PMF Y} {kept : X → Prop} {kept' : X → Y → Prop} {v : X → V} {w : X → Y → W} {S : PMF V} {L : V → PMF W} (h : Dominated p kept v S)
    (h' : ∀ a ∈ p.support, kept a → Dominated q (kept' a) (w a) (L (v a))) :
    Dominated (both p q) (fun z => kept z.1 ∧ kept' z.1 z.2) (fun z => (v z.1, w z.1 z.2)) (S.bind fun x => (L x).map (x, ·)) := by
  have h0 : Dominated p (fun a => a ∈ p.support ∧ kept a) v S := fun seen => le_trans (Iop.Proof.event_mono (t := {x | kept x ∧ v x = seen}) fun _ _ m => ⟨m.1.2, m.2⟩) (h seen)
  have := dominated_bind h0 (q := fun a => q.map (a, ·)) (kept' := fun z => (z.1 ∈ p.support ∧ kept z.1) ∧ kept' z.1 z.2) (w := fun z => (v z.1, w z.1 z.2)) (L := fun x => (L x).map (x, ·))
    (fun a k => dominated_push.2 (dominated_map (v a, ·) (h' a k.1 k.2) (fun _ m => m.2) fun _ => rfl)) fun a b m k => by
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact k.1
  exact fun seen => le_trans (Iop.Proof.event_mono fun _ s m => by exact ⟨⟨⟨(mem_both s).1, m.1.1⟩, m.1.2⟩, m.2⟩) (this seen)
theorem dominated_self (p : PMF X) (v : X → V) : Dominated p (fun _ => True) v (p.map v) := fun seen => by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  exact Iop.Proof.event_mono fun _ _ m => m.2
theorem dominated_on {p : PMF X} {kept kept' : X → Prop} {v : X → V} {v' : X → W} {S : PMF V} (g : V → W) (h : Dominated p kept v S)
    (k : ∀ x ∈ p.support, kept' x → kept x ∧ v' x = g (v x)) : Dominated p kept' v' (S.map g) := fun seen =>
  (Iop.Proof.event_mono (t := {x | kept x ∧ g (v x) = seen}) fun x s m => ⟨(k x s m.1).1, (k x s m.1).2.symm.trans m.2⟩).trans (dominated_map (kept' := kept) (view' := fun x => g (v x)) g h (fun _ => id) (fun _ => rfl) seen)
theorem bind_le_on {p : PMF X} {k : X → PMF Y} {E : Set Y} {δ : ℝ≥0∞} (h : ∀ x ∈ p.support, eventProbability (k x) E ≤ δ) : eventProbability (p.bind k) E ≤ δ := by
  rw [Twin.event_eq, tsum_bind]
  calc _ ≤ ∑' x, p x * δ := ENNReal.tsum_le_tsum fun x => by
        by_cases z : p x = 0
        · rw [z, zero_mul, zero_mul]
        · exact mul_le_mul' le_rfl (by rw [← Twin.event_eq]; exact h x z)
    _ = δ := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
theorem event_none {Ω : Type} {μ : PMF Ω} {E : Set Ω} {ε : ℝ≥0∞} (h : ∀ ω ∈ μ.support, ω ∉ E) : eventProbability μ E ≤ ε :=
  (Iop.Proof.event_mono (t := ∅) h).trans (by simp [eventProbability])
/-- Positions under other names. -/
theorem unguessable_from {Ω V V' P P' : Type} {μ : PMF Ω} {kept kept' : Ω → Prop} {view : Ω → V} {view' : Ω → V'} {part : Ω → P → Option Bytes} {part' : Ω → P' → Option Bytes} {Opens Opens' ε}
    (h : Unguessable μ kept view part Opens ε) (g : V → V') (source : P' → Option P) (inj : ∀ a b s, source a = some s → source b = some s → a = b)
    (same : ∀ ω ∈ μ.support, kept' ω → kept ω ∧ view' ω = g (view ω) ∧ ∀ a, part' ω a = (source a).bind (part ω) ∧ ∀ s ∈ source a, Opens ω s → Opens' ω a) : Unguessable μ kept' view' part' Opens' ε where
  new a string := by
    cases e : source a with
    | none => exact event_none fun ω m q => by have := q.2; rw [((same ω m q.1).2.2 a).1, e] at this; cases this
    | some s => exact le_trans (Iop.Proof.event_mono fun ω m q => by exact ⟨(same ω m q.1).1, by have := q.2; rwa [((same ω m q.1).2.2 a).1, e] at this⟩) (h.new s string)
  apart a b ne := by
    cases e : source a with
    | none => exact event_none fun ω m q => q.2.1 (by rw [((same ω m q.1).2.2 a).1, e]; rfl)
    | some s =>
      cases e' : source b with
      | none => exact event_none fun ω m q => q.2.1 (by rw [q.2.2, ((same ω m q.1).2.2 b).1, e']; rfl)
      | some s' =>
        refine le_trans (Iop.Proof.event_mono fun ω m q => ?_) (h.apart s s' fun x => ne (inj a b s e (x ▸ e')))
        obtain ⟨k, q⟩ := q
        rw [((same ω m k).2.2 a).1, ((same ω m k).2.2 b).1, e, e'] at q
        exact ⟨(same ω m k).1, q⟩
  shut a guess := by
    cases e : source a with
    | none => exact event_none fun ω m q => by have := q.2.2; rw [((same ω m q.1).2.2 a).1, e] at this; cases this
    | some s =>
      refine le_trans (Iop.Proof.event_mono fun ω m q => ?_) (h.shut s (guess ∘ g))
      obtain ⟨k, o, q⟩ := q
      rw [((same ω m k).2.2 a).1, e, (same ω m k).2.1] at q
      exact ⟨(same ω m k).1, fun x => o (((same ω m k).2.2 a).2 s e x), q⟩
theorem part_at {Name Name' α β : Type} {play : Play Name α} {wide : Play Name' β} {c c' : ℕ} {f : Name → Name'} (e : wide.sent[c']? = (play.sent[c]?).map (Prod.map f id)) (x) : wide.part (c', x) = play.part (c, x) := by
  simp only [Play.part, e]
  cases play.sent[c]? <;> rfl
end
end Ride
end FlashProve.Compiler
