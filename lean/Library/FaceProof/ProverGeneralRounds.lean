-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ProverGeneralRounds.lean: the file of a strategy that the rounds accept at all coins is read by the compiled rounds, under
every hash function.
-/
import Face.CompilerComplete
import FaceProof.ProverGeneralTrees

set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference

attribute [-simp] evaluate_hash

variable {Name α β : Type} [DecidableEq Name] (h : Hash)

/-- The writer's trees over the oracles. -/
def treesOf (oracles : List (Name × TreeShape × Leaves)) : List (Name × Tree) :=
  oracles.map fun oracle => (oracle.1, (oracle.2.1.build oracle.2.2).evaluate h)

/-- The reader's roots of the oracles. -/
def rootsOf (oracles : List (Name × TreeShape × Leaves)) : List (Name × TreeShape × Bytes) :=
  oracles.map fun oracle => (oracle.1, oracle.2.1, ((oracle.2.1.build oracle.2.2).evaluate h).root)

theorem lookup_map_second {γ δ : Type} (f : γ → δ) (name : Name) (l : List (Name × γ)) :
    (l.map fun e => (e.1, f e.2)).lookup name = (l.lookup name).map f := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [List.map_cons, List.lookup_cons, List.lookup_cons, ih]; split <;> rfl

theorem coins_values {γ : Type} (state : Bytes) (cell : γ → Cell) (l : List γ) :
    Coins l.length (l.map fun a => ((cell a).value state).evaluate h) := by
  refine ⟨by simp, fun coin m => ?_⟩
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 m
  cases cell a <;> exact length_hash h _

theorem coins_range (state : Bytes) (cell : ℕ → Cell) (count : ℕ) :
    Coins count ((List.range count).map fun a => ((cell a).value state).evaluate h) := by
  simpa using coins_values h state cell (List.range count)

theorem Reading.at_mapM_lift {γ δ : Type} (g : γ → DeterministicOracleAlgorithm δ) (l : List γ) (file : Bytes) :
    Reading.at h (l.mapM fun a => liftM (g a)) file = some (l.map fun a => (g a).evaluate h, file) :=
  Reading.at_mapM_of h file _ _ (fun a file => Reading.at_liftM h file (g a)) l

theorem Strategy.Always.run {property : β → Prop} {strategy : Strategy Name β} (always : strategy.Always property)
    (transcript : Transcript) (trees : List (Name × Tree)) (file : Bytes) :
    property ((strategy.run transcript trees file).evaluate h).2 := by
  induction strategy generalizing transcript trees file with
  | done result => exact always
  | message bytes next ih => exact ih always _ _ _
  | oracle name shape leaves next ih => simp only [Strategy.run, evaluate_bind]; exact ih always _ _ _
  | answer names places marked next ih => simp only [Strategy.run, evaluate_bind]; exact ih always _ _ _
  | coins count next ih =>
    simp only [Strategy.run, evaluate_bind, evaluate_mapM]
    exact ih _ (always _ (coins_range h _ _ count)) _ _ _
  | draw cells next ih =>
    simp only [Strategy.run, evaluate_bind, evaluate_mapM]
    exact ih _ (always _ (coins_values h _ id cells)) _ _ _
  | work bits next ih => simp only [Strategy.run, evaluate_bind]; exact ih _ (always _) _ _ _

theorem search_some {bits : ℕ} {state : Bytes} {v : ℕ} (tries : ℕ) : ∀ {first}, (search bits state tries first).evaluate h = some v →
    v < first + tries ∧ number ((hash (tagged 44 (state ++ littleEndian 8 v))).evaluate h) % 2 ^ bits = 0 := by
  induction tries with
  | zero => intro _ e; cases e
  | succ tries ih =>
    intro first e
    rw [search, evaluate_bind] at e
    by_cases q : number ((hash (tagged 44 (state ++ littleEndian 8 first))).evaluate h) % 2 ^ bits = 0
    · rw [if_pos q, evaluate_pure] at e
      obtain rfl := Option.some.inj e
      exact ⟨by omega, q⟩
    · rw [if_neg q] at e
      exact ⟨by have := (ih e).1; omega, (ih e).2⟩

theorem openings_read {oracles : List (Name × TreeShape × Leaves)} {places : List ℕ} :
    ∀ {names : List Name} {opened : List (TreeShape × Leaves)}, names.map (oracles.lookup ·) = opened.map some →
    (∀ oracle ∈ opened, ∀ place ∈ places, place < oracle.1.leaves ∧
      (oracle.2 place).2.length = oracle.1.leafLength ∧ (oracle.1.rule.saltLength = 0 ∨ (oracle.2 place).1.length = 32)) →
    ∀ rest, Reading.at h (names.mapM fun name => match (rootsOf h oracles).lookup name with
        | some (shape, root) => shape.opening root places
        | none => failure) ((names.filterMap ((treesOf h oracles).lookup ·)).flatMap (·.opening places) ++ rest) =
      some (opened.map fun oracle => places.map fun place => (oracle.2 place).2, rest)
  | [], [], _, _, _ => rfl
  | name :: names, oracle :: opened, found, fits, rest => by
    obtain ⟨a, b⟩ := List.cons.inj found
    replace a : oracles.lookup name = some oracle := a
    have e1 : (rootsOf h oracles).lookup name = some (oracle.1, ((oracle.1.build oracle.2).evaluate h).root) :=
      (lookup_map_second (fun o : TreeShape × Leaves => (o.1, ((o.1.build o.2).evaluate h).root)) name oracles).trans (by rw [a]; rfl)
    have e2 : (treesOf h oracles).lookup name = some ((oracle.1.build oracle.2).evaluate h) :=
      (lookup_map_second (fun o : TreeShape × Leaves => (o.1.build o.2).evaluate h) name oracles).trans (by rw [a]; rfl)
    rw [List.mapM_cons, List.filterMap_cons_some (f := fun x => (treesOf h oracles).lookup x) e2, List.flatMap_cons, List.append_assoc]
    simp only [Reading.at_bind, e1, oracle.1.opening_build h oracle.2 places (fits _ List.mem_cons_self), Option.bind_some,
      openings_read b fun o m => fits o (List.mem_cons_of_mem _ m), Reading.at_pure, List.map_cons]

/-- The writer appends to the file so far what the rounds read. -/
theorem Rounds.Accepts.run_after {dropped : β → Prop} {agree : β → α → Prop} {rounds : Rounds Name α} {strategy : Strategy Name β}
    {oracles : List (Name × TreeShape × Leaves)} (accepts : rounds.Accepts dropped agree strategy oracles) (transcript : Transcript)
    (file rest : Bytes) :
    let written := (strategy.run transcript (treesOf h oracles) file).evaluate h
    dropped written.2 ∨ ∃ outcome more, agree written.2 outcome ∧ written.1 = file ++ more ∧
      Reading.at h (rounds.run transcript (rootsOf h oracles)) (more ++ rest) = some (outcome, rest) := by
  induction strategy generalizing rounds oracles transcript file with
  | done result =>
    unfold Rounds.Accepts at accepts
    obtain always | ⟨outcome, rfl, a⟩ := accepts
    · exact .inl always
    · exact .inr ⟨outcome, [], a, (List.append_nil _).symm, rfl⟩
  | message bytes next ih =>
    unfold Rounds.Accepts at accepts
    obtain always | ⟨more, rfl, a⟩ := accepts
    · exact .inl (always.run h _ _ _)
    · simp only [Strategy.run, Rounds.run, Reading.at_bind]
      refine (ih a _ _).imp_right fun ⟨outcome, w, b, e, r⟩ => ⟨outcome, bytes ++ w, b, e.trans (List.append_assoc ..), ?_⟩
      simp only [List.append_assoc, Reading.at_read_append h rfl, Option.bind_some]
      exact r
  | oracle name shape leaves next ih =>
    unfold Rounds.Accepts at accepts
    obtain always | ⟨more, rfl, a⟩ := accepts
    · exact .inl (always.run h _ _ _)
    · simp only [Strategy.run, Rounds.run, Reading.at_bind, evaluate_bind]
      refine (ih a _ _).imp_right fun ⟨outcome, w, b, e, r⟩ => ⟨outcome, _ ++ w, b, e.trans (List.append_assoc ..), ?_⟩
      simp only [List.append_assoc, Reading.at_read_append h (shape.length_root h leaves), Option.bind_some,
        Reading.at_liftM, Reading.at_monadLift]
      exact r
  | coins count next ih =>
    unfold Rounds.Accepts at accepts
    obtain always | ⟨more, rfl, a⟩ := accepts
    · exact .inl (always.run h _ _ _)
    · simp only [Strategy.run, Rounds.run, Reading.at_bind, evaluate_bind, Option.bind_some, Reading.at_liftM, Reading.at_monadLift,
        evaluate_mapM, Reading.at_mapM_lift]
      exact ih _ (a _ (coins_range h _ _ count)) _ _
  | draw cells next ih =>
    unfold Rounds.Accepts at accepts
    obtain always | ⟨more, rfl, a⟩ := accepts
    · exact .inl (always.run h _ _ _)
    · simp only [Strategy.run, Rounds.run, Reading.at_bind, evaluate_bind, Option.bind_some, Reading.at_liftM, Reading.at_monadLift,
        evaluate_mapM, Reading.at_mapM_lift]
      exact ih _ (a _ (coins_values h _ id cells)) _ _
  | answer names places marked next ih =>
    unfold Rounds.Accepts at accepts
    obtain always | ⟨more, opened, rfl, found, fits, a⟩ := accepts
    · exact .inl (always.run h _ _ _)
    · simp only [Strategy.run, Rounds.run, Reading.at_bind, evaluate_bind]
      refine (ih a _ _).imp_right fun ⟨outcome, w, b, e, r⟩ => ⟨outcome, _ ++ w, b, e.trans (List.append_assoc ..), ?_⟩
      simp only [List.append_assoc]
      erw [openings_read h found fits]
      cases marked <;> simp only [Option.bind_some, Reading.at_liftM, Bool.false_eq_true, reduceIte] <;> exact r
  | work bits next ih =>
    unfold Rounds.Accepts at accepts
    obtain always | ⟨more, rfl, few, a, miss⟩ := accepts
    · exact .inl (always.run h _ _ _)
    · simp only [Strategy.run, Rounds.run, Reading.at_bind, evaluate_bind, Reading.at_liftM, Option.bind_some]
      generalize transcript.flush.evaluate h = t
      cases e : (search bits t.state (2 ^ (bits + 9)) 0).evaluate h with
      | none => exact .inl (miss.run h _ _ _)
      | some v =>
        obtain ⟨lt, ps⟩ := search_some h _ e
        have nb : number (littleEndian 8 v) = v := by
          rw [number_eq, littleEndian_eq, HashCore.ofLE_le]
          exact Nat.mod_eq_of_lt (lt.trans_le ((Nat.zero_add _).le.trans
            ((Nat.pow_le_pow_right two_pos (by omega : bits + 9 ≤ 64)).trans (by norm_num))))
        simp only [Option.getD_some, Option.isSome_some, reduceCtorEq, false_and, if_false, List.append_nil]
        refine (ih true a _ _).imp_right fun ⟨outcome, w, b, e, r⟩ => ⟨outcome, _ ++ w, b, e.trans (List.append_assoc ..), ?_⟩
        simp only [List.append_assoc,
          Reading.at_read_append h (show (littleEndian 8 v).length = 8 by simp [littleEndian]), Option.bind_some, Reading.at_bind,
          Reading.at_liftM, Reading.at_guard, nb]
        rw [if_pos ⟨by omega, ps⟩]
        exact r

/-- **The rounds read the strategy's file** under every hash function, from any state, and leave any rest. -/
theorem Rounds.Accepts.run {dropped : β → Prop} {agree : β → α → Prop} {rounds : Rounds Name α} {strategy : Strategy Name β}
    {oracles : List (Name × TreeShape × Leaves)} (accepts : rounds.Accepts dropped agree strategy oracles) (transcript : Transcript)
    (rest : Bytes) :
    let written := (strategy.run transcript (treesOf h oracles) []).evaluate h
    dropped written.2 ∨ ∃ outcome, agree written.2 outcome ∧
      Reading.at h (rounds.run transcript (rootsOf h oracles)) (written.1 ++ rest) = some (outcome, rest) :=
  (accepts.run_after h transcript [] rest).imp_right fun ⟨outcome, _, a, e, r⟩ => ⟨outcome, a, e ▸ r⟩

end FlashProve.Compiler
