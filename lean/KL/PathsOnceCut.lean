-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsOnceCut.lean: a one-time file gets the openings of its index. -/
import KL.PathsOnce
namespace KL.Paths
open FlashProve FlashProve.Compiler VerifiableInference HashCore.Game Counted
variable {N A β : Type} [DecidableEq N]
/-- First bytes with a tag, and the rounds of proof and link of the verifier that holds the word. -/
structure Direct (N : Type) where
  configuration : Bytes
  (rounds link : List Bytes → Bytes → Rounds N Bytes)
def Direct.part {N A : Type} (D : Option (Direct N)) (part : Committed N A) : Committed N A := { part with configuration := D.elim part.configuration (·.configuration), rounds := D.elim part.rounds (·.rounds) }
def Direct.links {N : Type} (D : Option (Direct N)) (link : LinkProof N) : LinkProof N := ⟨link.label, D.elim link.rounds (·.link)⟩
/-- What a one-time file holds ahead of its proof: options, roots and index, and the first state. -/
def ahead (part : Committed N A) (c : Commitment) : Reading ((Bytes × Bytes × Bytes × Bytes) × Transcript × List (N × TreeShape × Bytes)) := do
  let options ← read 2
  let sealRoot ← read 32
  let copiesRoot ← read 32
  let index ← read part.indexLength
  guard (options.all (·.toNat ≤ 1) ∧ (← part.commitment sealRoot) = c)
  let statement := part.configuration ++ (← part.fileHashes) ++ options ++ sealRoot ++ copiesRoot
  let anchorRoot ← part.unseal sealRoot
  pure ((options, sealRoot, copiesRoot, index), ← chain (littleEndian 32 0) part.label statement, [(part.anchor.1, part.anchor.2, anchorRoot), (part.sealName, part.sealShape, sealRoot)])
def headOf (a : Bytes × Bytes × Bytes × Bytes) : Bytes := a.1 ++ a.2.1 ++ a.2.2.1 ++ a.2.2.2
namespace Once
variable (K : Once N) (part : Committed N A)
/-- The file written anew, or as it was if it doesn't pass. -/
def rewrite (string : List Bytes) (c : Commitment) (file : Bytes) (own : List ℕ → Reading (List Bytes × Bytes)) : DeterministicOracleAlgorithm Bytes := do
  pure ((← (Reading.whole file do let a ← ahead (K.keyed part) c; let r ← recode K.name own (K.rounds string a.1.1) a.2.1 a.2.2; pure (headOf a.1 ++ r.2)).run).getD file)
def paste (string : List Bytes) (c : Commitment) (file : Bytes) (word : ℕ → Bytes) (tree : Tree) := K.rewrite part string c file (pasting word tree)
/-- No key and the library's proof, or a key that fits the word and these direct rounds. -/
def Honest (h : Hash) (string : List Bytes) : Option (Once N) → Option (Direct N) → (ℕ → Bytes) → Tree → Prop
  | none, D, _, _ => D = none
  | some K, D, word, tree => ∃ d ∈ D, (d.configuration = K.configuration ∧ d.link = K.link) ∧ (∀ o, inline K.name word (K.rounds string o) = d.rounds string o ∧ Calm K.name K.shape.leaves (K.rounds string o) true ∧
      (K.rounds string o = .reject ∨ ∃ next, K.rounds string o = .query [part.sealName] [0] false next)) ∧ (part.anchor.1 ≠ K.name ∧ part.sealName ≠ K.name ∧ part.anchor.1 ≠ part.sealName) ∧ Fills K.shape word ∧ K.root = (rootOf K.shape word).evaluate h ∧ tree = (treeOf K.shape word).evaluate h
end Once
variable {h : Hash} {part : Committed N A} {string : List Bytes} {c : Commitment} {file : Bytes}
theorem first_ahead (more) : Check.at h (firstWith part more string c file) = finished ((Reading.at h (ahead part c) file).bind fun a =>
    (Reading.at h ((part.rounds string a.1.1.1).run a.1.2.1 (a.1.2.2 ++ more)) a.2).bind fun r => if r.1 = a.1.1.2.2.2 then some ((headOf a.1.1, a.1.1.2.2.1, a.1.1.2.2.2), r.2) else none) := by
  simp only [firstWith, ahead, headOf, Reading.at_whole, Reading.at_bind, Option.bind_assoc, Rounds.start, Reading.at_liftM, Reading.at_pure, Option.bind_some, Reading.at_guard]
  congr 1; iterate 7 (refine Option.bind_congr fun _ _ => ?_)
  split <;> rfl
omit [DecidableEq N] in
theorem unseal_at {root x rest} : Reading.at h (part.unseal root) file = some (x, rest) ↔ rest = file ∧ ∃ y, Reading.at h (part.sealShape.opening root [0]) file = some y ∧
    (part.point (y.1.flatten.take 32)).evaluate h = (y.1.flatten.drop 32).take 32 ∧ x = y.1.flatten.take 32 := by
  have a : Reading.at h (get : Reading Bytes) file = some (file, file) := rfl
  have b (u v : Bytes) : Reading.at h (set u : Reading PUnit) v = some (⟨⟩, u) := rfl
  simp only [Committed.unseal, Reading.at_bind, a, b, Option.bind_some, Reading.at_liftM, Reading.at_guard, Reading.at_pure, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  exact ⟨fun ⟨y, e, _, ⟨k, rfl⟩, u, v⟩ => ⟨v.symm, y, e, k, u.symm⟩, fun ⟨v, y, e, k, u⟩ => ⟨y, e, _, ⟨k, rfl⟩, u.symm, v.symm⟩⟩
omit [DecidableEq N] in
theorem ahead_at {a rest} (e : Reading.at h (ahead part c) file = some (a, rest)) : file = headOf a.1 ++ rest ∧ (headOf a.1).length = 66 + part.indexLength ∧ a.2.1.pending = [] ∧
    (∃ x, a.2.2 = [(part.anchor.1, part.anchor.2, x), (part.sealName, part.sealShape, a.1.2.1)]) ∧ ∃ y, Reading.at h (part.sealShape.opening a.1.2.1 [0]) rest = some y ∧
      ∀ rest' z, Reading.at h (part.sealShape.opening a.1.2.1 [0]) rest' = some (y.1, z) → Reading.at h (ahead part c) (headOf a.1 ++ rest') = some (a, rest') := by
  simp only [ahead, Reading.at_bind, Reading.at_read, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Reading.at_liftM, Reading.at_guard, Reading.at_pure, Prod.exists, unseal_at, Prod.mk.injEq] at e
  obtain ⟨o, _, ⟨l₁, rfl, rfl⟩, s, _, ⟨l₂, rfl, rfl⟩, r, _, ⟨l₃, rfl, rfl⟩, i, _, ⟨l₄, rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨g, -, rfl⟩, _, _, ⟨rfl, rfl⟩, x, _, ⟨rfl, y, z, k, p, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := e
  have m₁ := List.length_take_of_le l₁; have m₂ := List.length_take_of_le l₂; have m₃ := List.length_take_of_le l₃; have m₄ := List.length_take_of_le l₄
  refine ⟨by simp only [headOf, List.append_assoc, List.take_append_drop], by simp only [headOf, List.length_append, m₁, m₂, m₃, m₄], by simp only [chain, evaluate_bind, evaluate_pure], ⟨_, rfl⟩, _, k, fun rest' z' k' => ?_⟩
  have u := (unseal_at (h := h) (part := part)).2 ⟨rfl, _, k', p, rfl⟩
  simp only [ahead, headOf, Reading.at_bind, List.append_assoc, Reading.at_read_append h m₁, Reading.at_read_append h m₂, Reading.at_read_append h m₃, Reading.at_read_append h m₄, Option.bind_some, Reading.at_liftM,
    Reading.at_guard, if_pos g, u, Reading.at_pure]
/-- **A one-time file that passes where the word is held passes, with symbols and paths, under the honest key.** Its head stays. -/
theorem Once.paste_passes {K : Once N} {D word tree} (honest : Once.Honest part h string (some K) D word tree) {q} (yes : Check.at h ((Direct.part D part).first string c file none) = some q) :
    let out := (K.paste part string c file word tree).evaluate h
    Check.at h (K.first part string c out) = some q ∧ out.take (66 + part.indexLength) = file.take (66 + part.indexLength) := by
  obtain ⟨d, ⟨⟩, ⟨same, -⟩, fits, ⟨n₁, n₂, n₃⟩, fills, root, rfl⟩ := honest
  rw [← firstWith_nil, first_ahead] at yes
  obtain ⟨⟨q', z⟩, one, fin⟩ := Option.bind_eq_some_iff.1 (show Option.bind _ _ = _ from yes)
  obtain ⟨u, v⟩ := Option.ite_none_right_eq_some.1 fin
  obtain rfl : z = [] := u; obtain rfl : q' = q := Option.some.inj v; clear yes
  obtain ⟨⟨a, rest⟩, e, yes⟩ := Option.bind_eq_some_iff.1 one
  obtain ⟨⟨r, _⟩, run, yes⟩ := Option.bind_eq_some_iff.1 yes
  obtain ⟨rfl, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 yes
  replace e : Reading.at h (ahead (K.keyed part) c) file = some (a, rest) := by rw [← e]; simp only [ahead, Direct.part, Option.elim_some, same]; rfl
  obtain ⟨rfl, long, empty, ⟨x, roots⟩, y, seen, again⟩ := ahead_at e
  replace run : Reading.at h ((d.rounds string a.1.1).run a.2.1 a.2.2) rest = some (a.1.2.2.2, []) := by rw [← run, List.append_nil]; rfl
  rw [← (fits _).1, ← held_eq K.name word ((treeOf K.shape word).evaluate h), at_fst] at run
  obtain ⟨out, run⟩ := run
  have other : ∀ e ∈ a.2.2, e.1 ≠ K.name := by rw [roots]; exact List.forall_mem_cons.2 ⟨n₁, List.forall_mem_singleton.2 n₂⟩
  have k := Paths.paste_passes fills (fits _).2.1 (fun _ => empty) other run []
  have made : (K.paste part string c (headOf a.1 ++ rest) word ((treeOf K.shape word).evaluate h)).evaluate h = headOf a.1 ++ out := by
    rw [paste, rewrite, evaluate_bind, evaluate_pure]
    refine congrArg (Option.getD · _) (show Check.at h _ = some (headOf a.1 ++ out) from ?_)
    simp only [Reading.at_whole, Reading.at_bind, e, Option.bind_some, run, Reading.at_pure]; rfl
  have peek : ∃ z, Reading.at h (part.sealShape.opening a.1.2.1 [0]) out = some (y.1, z) := by
    obtain no | ⟨next, is⟩ := (fits a.1.1).2.2; · rw [no] at run; cases run
    rw [is, recode, if_neg (by simpa using n₂), Reading.at_bind] at run
    obtain ⟨⟨⟨f, u⟩, mid⟩, s, run⟩ := Option.bind_eq_some_iff.1 run
    simp only [Reading.at_bind, Option.bind_eq_some_iff, Reading.at_pure, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨_, -, ⟨⟨_, w⟩, _⟩, -, ⟨-, rfl⟩, -⟩ := run
    have look : openAll a.2.2 [part.sealName] [0] = (part.sealShape.opening a.1.2.1 [0] >>= fun v => pure [v]) := by
      rw [roots]; simp only [openAll, List.mapM_cons, List.mapM_nil, List.lookup_cons, beq_false_of_ne n₃.symm, beq_self_eq_true, pure_bind]; rfl
    obtain ⟨used, rfl, loc⟩ := Local.opening (h := h) part.sealShape a.1.2.1 [0] _ _ _ seen
    have : Reading.at h (spent (openAll a.2.2 [part.sealName] [0])) (used ++ y.2) = some (([y.1], used), y.2) := by
      refine (Check.at_bind h (openAll a.2.2 [part.sealName] [0] (used ++ y.2)) _).trans ?_
      rw [show Check.at h (openAll a.2.2 [part.sealName] [0] (used ++ y.2)) = some ([y.1], y.2) from by rw [look]; exact (Reading.at_bind ..).trans (by rw [loc]; rfl)]; simp
    cases this.symm.trans s
    exact ⟨_, loc _⟩
  intro o; simp only [o, made]
  refine ⟨?_, by rw [List.take_left' long, List.take_left' long]⟩
  rw [List.append_nil, ← root] at k
  rw [first, first_ahead, again _ _ peek.choose_spec, Option.bind_some, show Reading.at h _ out = _ from k]; simp [finished]
/-- With a digest kept, the check reads the head alone. -/
theorem check_kept {part' : Committed N A} {D} (e : part' = Direct.part D part) {names k link file'} (yes : Check.at h (part'.check string c file names k) = some link) (same : file'.take (66 + part.indexLength) = file.take (66 + part.indexLength)) :
    Check.at h (part.check string c file' names (some ((part.keep c file').evaluate h))) = some link := by
  subst e
  rw [Committed.check, Check.at_bind] at yes ⊢; obtain ⟨q, a, b⟩ := Option.bind_eq_some_iff.1 yes
  refine Option.bind_eq_some_iff.2 ⟨q, ?_, b⟩
  simp only [Reading.at_whole, finished, Reading.at_bind, Reading.at_read, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Reading.at_liftM, Reading.at_guard, Reading.at_pure] at a
  obtain ⟨_, ⟨_, ⟨l₁, rfl⟩, _, ⟨l₂, rfl⟩, _, ⟨l₃, rfl⟩, _, ⟨l₄, rfl⟩, _, rfl, _, ⟨g, rfl⟩, _, rfl, _, -, rfl⟩, -, rfl⟩ := a
  dsimp only at l₂ l₃ l₄ g ⊢
  have m₁ := List.length_take_of_le l₁; have m₂ := List.length_take_of_le l₂; have m₃ := List.length_take_of_le l₃; have m₄ : (List.take part.indexLength (((file.drop 2).drop 32).drop 32)).length = part.indexLength := List.length_take_of_le l₄
  have cut : file' = file.take 2 ++ ((file.drop 2).take 32 ++ (((file.drop 2).drop 32).take 32 ++ ((((file.drop 2).drop 32).drop 32).take part.indexLength ++ file'.drop (66 + part.indexLength)))) := by
    rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.take_add, List.drop_drop, ← List.take_add, List.drop_drop, ← List.take_add, ← same, List.take_append_drop]
  generalize (part.keep c file').evaluate h = d, e : (part.keep c file') = kp
  have b (u v : Bytes) : Reading.at h (set u : Reading PUnit) v = some (⟨⟩, u) := rfl
  conv_lhs => rw [Reading.at_whole, cut]
  simp only [Reading.at_bind, Reading.at_read_append h m₁, Reading.at_read_append h m₂, Reading.at_read_append h m₃, Reading.at_read_append h m₄, Option.bind_some, Reading.at_liftM, Reading.at_guard,
    if_pos (show _ ∧ (part.commitment _).evaluate h = c from g), reduceCtorEq, if_false, if_true, b, Reading.at_pure]
  rfl
/-- **Files and links that pass where the word is held pass, pasted, under the honest key**, and give the batch the same. -/
theorem Once.resolve_passes {K : Option (Once N)} {D word tree link linkFile names u i} (honest : Once.Honest part h string K D word tree) (a : Check.at h ((Direct.part D part).resolve (Direct.links D link) string c file none linkFile none) = some u)
    (b : Check.at h ((Direct.part D part).check string c u.1 names u.2) = some i) :
    ∃ u', Check.at h (Once.resolve part link K string c ((K.elim (pure file) fun K => K.paste part string c file word tree).evaluate h) linkFile) = some u' ∧ Check.at h (part.check string c u'.1 names u'.2) = some i := by
  obtain _ | K := K; · cases honest; exact ⟨u, a, b⟩
  have head {x y : Bytes} (e : x.take (66 + part.indexLength) = y.take (66 + part.indexLength)) : x.head? = y.head? := by
    have := congrArg List.head? e; rwa [List.head?_take, List.head?_take, if_neg (by omega), if_neg (by omega)] at this
  simp only [Committed.resolve, Check.at_bind, Check.at_guard, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at a
  obtain ⟨_, ⟨zero, -⟩, a⟩ := a
  simp only [Option.elim_some, Once.resolve, Once.under, Check.at_bind, Check.at_guard]
  cases linkFile with
  | none =>
    cases a
    have b' := b; rw [Committed.check, Check.at_bind] at b'; obtain ⟨q, x, -⟩ := Option.bind_eq_some_iff.1 b'
    obtain ⟨k, same⟩ := Once.paste_passes honest (q := q) x
    dsimp only at k same b
    let out := (K.paste part string c file word tree).evaluate h
    refine ⟨(out, some ((part.keep c out).evaluate h)), by rw [if_pos ((head same).trans zero), Option.bind_some, k]; simp only [Option.bind_some, Check.at_bind, Check.at_liftM, Check.at_pure]; rfl,
      check_kept rfl b same⟩
  | some l =>
    simp only [Check.at_bind, Check.at_guard, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Check.at_liftM, Check.at_pure, Option.some.injEq] at a
    obtain ⟨_, ⟨one, -⟩, q, x, q', y, _, rfl, rfl⟩ := a
    obtain ⟨k, same⟩ := Once.paste_passes honest x
    obtain ⟨d, ⟨⟩, ⟨e₁, e₂⟩, -⟩ := honest
    replace y : Check.at h ((K.linked part link).first string c l none) = some q' := by rw [← y]; simp only [Direct.part, Direct.links, Option.elim_some, e₁, e₂]; rfl
    exact ⟨(l, some ((part.keep c l).evaluate h)), by rw [if_pos ((head same).trans zero), Option.bind_some, k]; simp only [Option.bind_some, Check.at_bind, Check.at_guard, if_pos one, y, Check.at_liftM, Check.at_pure], check_kept rfl b rfl⟩
theorem Once.paste_few {K : Once N} {word tree n m} (head : Few (ahead (K.keyed part) c) n fun a => ∀ e ∈ a.2.2, Small 35 e.2.1)
    (rounds : ∀ o t roots, (∀ e ∈ roots, Small 35 e.2.1) → Few (recode K.name (pasting word tree) (K.rounds string o) t roots) m Any) : FewAlg (K.paste part string c file word tree) (n + m) Any :=
  FewAlg.bind (P := fun o => ∀ u ∈ o, Any u) (a := n + m) (few_whole (Counted.step head (fun _ k => Counted.step (rounds _ _ _ k) (fun _ _ => done trivial) (by omega)) (by omega))) (fun _ _ => trivial) le_rfl
end KL.Paths
