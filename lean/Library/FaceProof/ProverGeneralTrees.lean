-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ProverGeneralTrees.lean: the compiler's reader of Merkle paths reads what its writer writes, under every hash function.
-/
import FaceProof.CompilerBase_0

set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference

attribute [-simp] evaluate_hash

variable {α β : Type} (h : Hash)

@[simp] theorem length_of_littleEndian (k n : ℕ) : (littleEndian k n).length = k := by simp [littleEndian]

theorem number_littleEndian {n : ℕ} (hn : n < 2 ^ 32) : number (littleEndian 4 n) = n := by
  rw [number_eq, littleEndian_eq, HashCore.ofLE_le]; exact Nat.mod_eq_of_lt (by omega)

@[simp] theorem length_digestBytes (d : Digest) : (digestBytes d).length = 32 := length_of_littleEndian _ _

@[simp] theorem length_hash (x : Bytes) : ((hash x).evaluate h).length = 32 := length_digestBytes (h _)

theorem Reading.at_read_append {n : ℕ} {a : Bytes} (ha : a.length = n) (rest : Bytes) :
    Reading.at h (read n) (a ++ rest) = some (a, rest) := by
  subst ha; simp

/-- A map whose steps each read their own piece. -/
theorem Reading.at_mapM_flatMap (f : α → Reading β) (w : α → Bytes) (g : α → β) (l : List α)
    (hf : ∀ a ∈ l, ∀ rest, Reading.at h (f a) (w a ++ rest) = some (g a, rest)) (rest : Bytes) :
    Reading.at h (l.mapM f) (l.flatMap w ++ rest) = some (l.map g, rest) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.flatMap_cons, List.append_assoc]
    simp only [Reading.at_bind, hf a List.mem_cons_self, ih fun b hb => hf b (List.mem_cons_of_mem _ hb), Option.bind_some,
      Reading.at_pure, List.map_cons]

theorem levelAbove_facts : ∀ level : List Bytes, let above := (levelAbove level).evaluate h
    above.length = (level.length + 1) / 2 ∧ ((∀ d ∈ level, d.length = 32) → ∀ d ∈ above, d.length = 32) ∧
    ∀ p, 2 * p < level.length → above.getD p [] = if 2 * p + 1 < level.length then
      (hash (level.getD (2 * p) [] ++ level.getD (2 * p + 1) [])).evaluate h else level.getD (2 * p) []
  | [] => by simp [levelAbove]
  | [a] => by
    simp only [levelAbove, evaluate_pure]
    refine ⟨by simp, id, fun p hp => ?_⟩
    obtain rfl : p = 0 := by simp at hp; omega
    simp
  | a :: b :: rest => by
    obtain ⟨h1, h2, h3⟩ := levelAbove_facts rest
    simp only [levelAbove, evaluate_bind, evaluate_pure, List.length_cons]
    refine ⟨by omega, fun hd d m => ?_, fun p hp => ?_⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact length_hash h _
      · exact h2 (fun d m => hd d (by simp [m])) d m
    · cases p with
      | zero => simp
      | succ p =>
        rw [List.getD_cons_succ, h3 p (by omega)]
        simp only [Nat.mul_add, List.getD_cons_succ, Nat.mul_one, Nat.add_lt_add_iff_right]
        simp only [show ∀ n, 2 * p + 2 < n + 1 ↔ 2 * p + 1 < n from fun n => by omega]

theorem levelsAbove_cons (n : ℕ) (level : List Bytes) : ∃ more, (levelsAbove n level).evaluate h = level :: more := by
  cases n <;> simp [levelsAbove]

theorem top_levelsAbove : ∀ (n : ℕ) (level : List Bytes), top ((levelsAbove n level).evaluate h) = (rootAbove n level).evaluate h
  | 0, _ => rfl
  | n + 1, level => by
    obtain ⟨more, e⟩ := levelsAbove_cons h n ((levelAbove level).evaluate h)
    simp only [levelsAbove, rootAbove, evaluate_bind, evaluate_pure, ← top_levelsAbove n, e]
    rfl

theorem length_rootAbove : ∀ (n : ℕ) (level : List Bytes), (∀ d ∈ level, d.length = 32) → ((rootAbove n level).evaluate h).length = 32
  | 0, [], _ => length_of_littleEndian _ _
  | 0, a :: _, hd => hd a List.mem_cons_self
  | n + 1, level, hd => by
    simp only [rootAbove, evaluate_bind]
    exact length_rootAbove n _ ((levelAbove_facts h level).2.1 hd)

theorem lookup_map_self (g : ℕ → Bytes) {q : ℕ} : ∀ {l : List ℕ}, q ∈ l → (l.map fun p => (p, g p)).lookup q = some (g q)
  | a :: l, m => by
    rw [List.map_cons, List.lookup_cons]
    by_cases e : q = a
    · simp [e]
    · rw [beq_false_of_ne e]; exact lookup_map_self g ((List.mem_cons.1 m).resolve_left e)

theorem climb_neighbours : ∀ (n : ℕ) (level : List Bytes) (places : List ℕ) (rest : Bytes), level.length ≤ 2 ^ n →
    (∀ d ∈ level, d.length = 32) → (∀ p ∈ places, p < level.length) →
    ∃ tops, Reading.at h (climb n level.length (places.map fun p => (p, level.getD p [])))
      (neighbours ((levelsAbove n level).evaluate h) places ++ rest) = some (tops, rest) ∧
      ∀ node ∈ tops, node.2 = (rootAbove n level).evaluate h
  | 0, level, places, rest, hl, _, hp => by
    refine ⟨_, rfl, fun node m => ?_⟩
    obtain ⟨p, mp, rfl⟩ := List.mem_map.1 m
    have := hp p mp
    obtain rfl : p = 0 := by simp at hl; omega
    cases level with
    | nil => simp at this
    | cons a _ => rfl
  | n + 1, level, places, rest, hl, hd, hp => by
    obtain ⟨h1, h2, h3⟩ := levelAbove_facts h level
    obtain ⟨more, e⟩ := levelsAbove_cons h n ((levelAbove level).evaluate h)
    have half : ∀ q ∈ (places.map (· / 2)).eraseDups, ∃ p ∈ places, p / 2 = q := fun q m => by simpa using m
    obtain ⟨tops, ih, ht⟩ := climb_neighbours n ((levelAbove level).evaluate h) (places.map (· / 2)).eraseDups rest
      (by rw [h1, Nat.pow_succ] at *; omega) (h2 hd) (fun q m => by obtain ⟨p, mp, rfl⟩ := half q m; have := hp p mp; omega)
    refine ⟨tops, ?_, by simpa only [rootAbove, evaluate_bind] using ht⟩
    have places_eq : (places.map fun p => (p, level.getD p [])).map (·.1) = places := by simp [Function.comp_def]
    simp only [levelsAbove, evaluate_bind, evaluate_pure, climb, places_eq, Reading.at_bind]
    rw [e, neighbours, ← e, List.append_assoc, Reading.at_mapM_flatMap h _ _ (fun p => (p, level.getD p []))]
    swap
    · intro p m rest
      have lt : p < level.length := by simp only [List.mem_filter, decide_eq_true_eq] at m; exact m.2.1
      rw [Reading.at_bind, Reading.at_read_append h (hd _ (by simp [List.getD, lt]))]; rfl
    simp only [Option.bind_some, ← List.map_append]
    have step := Reading.at_mapM_flatMap h (fun place => if 2 * place + 1 < level.length then (do
        pure (place, ← hash ((((places ++ (places.map (· ^^^ 1)).filter fun place => place < level.length ∧ place ∉ places).map
          fun p => (p, level.getD p [])).lookup (2 * place)).getD (littleEndian 32 0) ++
          (((places ++ (places.map (· ^^^ 1)).filter fun place => place < level.length ∧ place ∉ places).map
          fun p => (p, level.getD p [])).lookup (2 * place + 1)).getD (littleEndian 32 0))) : Reading (ℕ × Bytes))
        else pure (place, (((places ++ (places.map (· ^^^ 1)).filter fun place => place < level.length ∧ place ∉ places).map
          fun p => (p, level.getD p [])).lookup (2 * place)).getD (littleEndian 32 0)))
      (fun _ => []) (fun q => (q, ((levelAbove level).evaluate h).getD q [])) (places.map (· / 2)).eraseDups ?_
      (neighbours ((levelsAbove n ((levelAbove level).evaluate h)).evaluate h) (places.map (· / 2)).eraseDups ++ rest)
    · rw [List.flatMap_eq_nil_iff.2 fun _ _ => rfl, List.nil_append] at step
      rw [step, Option.bind_some, ← h1]; exact ih
    intro q m rest
    obtain ⟨p, mp, rfl⟩ := half q m
    have lt := hp p mp
    have x : (p % 2 = 0 ∧ p ^^^ 1 = p + 1) ∨ (p % 2 = 1 ∧ p ^^^ 1 = p - 1) := by
      rcases Nat.even_or_odd p with c | c
      · exact .inl ⟨Nat.even_iff.1 c, Nat.xor_one_of_even c⟩
      · exact .inr ⟨Nat.odd_iff.1 c, Nat.xor_one_of_odd c⟩
    have known : ∀ r, r < level.length → r / 2 = p / 2 →
        r ∈ places ++ (places.map (· ^^^ 1)).filter fun place => place < level.length ∧ place ∉ places := fun r hr e => by
      by_cases c : r ∈ places
      · exact List.mem_append_left _ c
      · refine List.mem_append_right _ (List.mem_filter.2 ⟨List.mem_map.2 ⟨p, mp, ?_⟩, by simp [hr, c]⟩)
        have : r ≠ p := fun e => c (e ▸ mp)
        omega
    rw [h3 _ (by omega), List.nil_append]
    split
    · simp only [Reading.at_bind, Reading.at_liftM, Reading.at_monadLift, Option.bind_some, Reading.at_pure]
      rw [lookup_map_self _ (known _ (by omega) (by omega)), lookup_map_self _ (known _ (by omega) (by omega))]; rfl
    · rw [lookup_map_self _ (known _ (by omega) (by omega))]; rfl

theorem length_top {level : List Bytes} (hd : ∀ d ∈ level, d.length = 32) : (top ((levels level).evaluate h)).length = 32 := by
  rw [levels, top_levelsAbove]; exact length_rootAbove h _ _ hd

/-- The paths that the writer gives lead to the root. -/
theorem checkPaths_neighbours {level : List Bytes} (hd : ∀ d ∈ level, d.length = 32) {places : List ℕ}
    (hp : ∀ p ∈ places, p < level.length) (rest : Bytes) :
    Reading.at h (checkPaths level.length (top ((levels level).evaluate h)) (places.map fun p => (p, level.getD p [])))
      (neighbours ((levels level).evaluate h) places ++ rest) = some ((), rest) := by
  obtain ⟨tops, e, ht⟩ := climb_neighbours h _ level places rest (Nat.le_pow_clog (by omega) _) hd hp
  have a : ∀ digest ∈ places.map fun p => (p, level.getD p []), digest.1 < level.length := by simpa using hp
  simp only [checkPaths, Reading.at_bind, Reading.at_guard, if_pos a, Option.bind_some, levels, e, top_levelsAbove, if_pos ht]

/-- One path, in a tree over the values of a function. -/
theorem checkPaths_one {n : ℕ} {level : List Bytes} (hn : level.length = n) (hd : ∀ d ∈ level, d.length = 32) {p : ℕ} (hp : p < n)
    {d : Bytes} (e : level.getD p [] = d) :
    Reading.at h (checkPaths n (top ((levels level).evaluate h)) [(p, d)]) (neighbours ((levels level).evaluate h) [p]) =
      some ((), []) := by
  subst hn e
  simpa only [List.append_nil] using! checkPaths_neighbours h hd (places := [p]) (by simpa using hp) []

theorem levelOfFours_facts : ∀ level : List Bytes, let above := (levelOfFours level).evaluate h
    above.length = level.length / 4 ∧ (∀ d ∈ above, d.length = 32) ∧
    ∀ p < level.length / 4, above.getD p [] = (hash (level.getD (4 * p) [] ++ level.getD (4 * p + 1) [] ++
      level.getD (4 * p + 2) [] ++ level.getD (4 * p + 3) [])).evaluate h
  | [] | [_] | [_, _] | [_, _, _] => by simp [levelOfFours]
  | a :: b :: c :: d :: rest => by
    obtain ⟨h1, h2, h3⟩ := levelOfFours_facts rest
    simp only [levelOfFours, evaluate_bind, evaluate_pure, List.length_cons]
    refine ⟨by omega, List.forall_mem_cons.2 ⟨length_hash h _, h2⟩, fun p hp => ?_⟩
    cases p with
    | zero => rfl
    | succ p =>
      rw [List.getD_cons_succ, h3 p (by omega)]
      simp only [Nat.mul_add, Nat.mul_one, Nat.add_right_comm _ 4]
      rfl

theorem known_inFours {places : List ℕ} {r : ℕ} (hr : r / 4 ∈ foursAbove places) : r ∈ places ++ besideInFours places := by
  by_cases c : r ∈ places
  · exact List.mem_append_left _ c
  · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hr, List.mem_filter.2 ⟨?_, by simpa using c⟩⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

/-- The digests that the writer gives beside the leaves lead to the nodes over four leaves. -/
theorem climbFours_beside {level : List Bytes} (four : 4 ∣ level.length) (hd : ∀ d ∈ level, d.length = 32) {places : List ℕ}
    (hp : ∀ p ∈ places, p < level.length) (rest : Bytes) :
    Reading.at h (climbFours (places.map fun p => (p, level.getD p []))) ((besideInFours places).flatMap (level.getD · (littleEndian 32 0)) ++ rest) =
      some ((foursAbove places).map fun q => (q, ((levelOfFours level).evaluate h).getD q []), rest) := by
  have low : ∀ q ∈ foursAbove places, q < level.length / 4 := fun q m => by
    obtain ⟨p, mp, rfl⟩ : ∃ p ∈ places, p / 4 = q := by simpa [foursAbove] using m
    have := hp p mp
    omega
  have places_eq : (places.map fun p => (p, level.getD p [])).map (·.1) = places := by simp [Function.comp_def]
  simp only [climbFours, places_eq, Reading.at_bind]
  rw [Reading.at_mapM_flatMap h _ _ (fun p => (p, level.getD p []))]
  swap
  · intro p m rest
    obtain ⟨q, mq, m⟩ := List.mem_flatMap.1 m
    have := low q mq
    have lt : p < level.length := by
      have := (List.mem_filter.1 m).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
    rw [Reading.at_bind, Reading.at_read_append h (hd _ (by simp [List.getD, lt]))]
    simp [List.getD, lt]
  simp only [Option.bind_some, ← List.map_append]
  refine Eq.trans (congrArg _ ?_) (Reading.at_mapM_flatMap h _ (fun _ => []) _ _ (fun q m rest => ?_) rest)
  · rw [List.flatMap_eq_nil_iff.2 fun _ _ => rfl, List.nil_append]
  · have k := fun r (e : r / 4 = q) => lookup_map_self (fun p => level.getD p []) (known_inFours (e ▸ m))
    simp only [Reading.at_bind, Reading.at_liftM, Reading.at_monadLift, Option.bind_some, Reading.at_pure, List.nil_append]
    rw [k _ (by omega), k _ (by omega), k _ (by omega), k _ (by omega), (levelOfFours_facts h level).2.2 q (low q m)]; rfl

theorem length_leafHash (rule : LeafRule) (place : ℕ) (salt content : Bytes) : ((rule.hash place salt content).evaluate h).length = 32 := by
  cases rule <;> simp [LeafRule.hash]

theorem TreeShape.build_root (shape : TreeShape) (leaf : Leaves) : ((shape.build leaf).evaluate h).root = (shape.root leaf).evaluate h := by
  by_cases c : shape.InFours <;> simp [TreeShape.build, TreeShape.root, levels, top_levelsAbove, c, (levelOfFours_facts h _).1]

theorem TreeShape.length_root (shape : TreeShape) (leaf : Leaves) : ((shape.build leaf).evaluate h).root.length = 32 := by
  by_cases c : shape.InFours <;> simp only [TreeShape.build, evaluate_bind, evaluate_pure, evaluate_mapM, c, if_true, if_false]
  · exact length_top h (levelOfFours_facts h _).2.1
  · exact length_top h (by simp [length_leafHash])

/-- An opening of a built tree is read, and gives the contents of the leaves. -/
theorem TreeShape.opening_build (shape : TreeShape) (leaf : Leaves) (places : List ℕ) (hp : ∀ place ∈ places, place < shape.leaves ∧
      (leaf place).2.length = shape.leafLength ∧ (shape.rule.saltLength = 0 ∨ (leaf place).1.length = 32)) (rest : Bytes) :
    Reading.at h (shape.opening ((shape.build leaf).evaluate h).root places) (((shape.build leaf).evaluate h).opening places ++ rest) =
      some (places.map fun place => (leaf place).2, rest) := by
  obtain ⟨level, hl⟩ : ∃ level, (List.range shape.leaves).map (fun place => (shape.rule.hash place (leaf place).1 (leaf place).2).evaluate h) = level := ⟨_, rfl⟩
  have hn : level.length = shape.leaves := by simp [← hl]
  have hd : ∀ d ∈ level, d.length = 32 := by simp [← hl, length_leafHash]
  have low : ∀ p ∈ places, p < level.length := fun p m => hn ▸ (hp p m).1
  obtain ⟨more, e, run⟩ : ∃ more, ((shape.build leaf).evaluate h).opening places =
      (places.flatMap fun place => (leaf place).1.take shape.rule.saltLength ++ (leaf place).2) ++ more ∧
      Reading.at h (shape.checkLeaves ((shape.build leaf).evaluate h).root (places.map fun p => (p, level.getD p []))) (more ++ rest) = some ((), rest) := by
    by_cases c : shape.InFours <;>
      simp only [TreeShape.build, TreeShape.checkLeaves, evaluate_bind, evaluate_pure, evaluate_mapM, hl, c, if_true, if_false] <;> refine ⟨_, rfl, ?_⟩
    · obtain ⟨h1, h2, -⟩ := levelOfFours_facts h level
      rw [Reading.at_bind, List.append_assoc, climbFours_beside h (hn ▸ c.2.1) hd low, Option.bind_some, ← hn, ← h1]
      refine checkPaths_neighbours h h2 (fun q m => ?_) rest
      obtain ⟨p, mp, rfl⟩ : ∃ p ∈ places, p / 4 = q := by simpa [foursAbove] using m
      have := low p mp
      have := c.2.1
      omega
    · rw [← hn]; exact checkPaths_neighbours h hd low rest
  simp only [TreeShape.opening, Reading.at_bind]
  rw [e, List.append_assoc, Reading.at_mapM_flatMap h _ _ (fun p => ((leaf p).2, p, level.getD p []))]
  · simp only [Option.bind_some, List.map_map, Function.comp_def]
    rw [run]
    rfl
  · intro p m rest
    obtain ⟨a, b, c⟩ := hp p m
    have salt : ((leaf p).1.take shape.rule.saltLength).length = shape.rule.saltLength ∧
        shape.rule.hash p ((leaf p).1.take shape.rule.saltLength) (leaf p).2 = shape.rule.hash p (leaf p).1 (leaf p).2 := by
      revert c
      cases shape.rule <;> simp +contextual [LeafRule.saltLength, LeafRule.hash, List.take_of_length_le]
    simp only [Reading.at_bind, List.append_assoc, Reading.at_read_append h salt.1, Reading.at_read_append h b, Option.bind_some,
      Reading.at_liftM, Reading.at_monadLift, Reading.at_pure, salt.2]
    simp [← hl, List.getD, a]

end FlashProve.Compiler
