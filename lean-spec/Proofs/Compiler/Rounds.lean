-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Compiler.Eval
import Proofs.Standard.Oracle

/-! Trees, transcripts and the run of a verifier are the implementation's. -/

noncomputable section
namespace Proofs.Compiler
open Statements
variable {α β : Type} {h : Hash}

/-- Two readings agree at a hash function. -/
def Same (h : Hash) (r : Reading α) (r' : FlashProve.Compiler.Reading α) : Prop :=
  ∀ file, Reading.at h r file = FlashProve.Compiler.Reading.at h r' file

theorem Same.ret (a : α) : Same h (pure a) (pure a) := fun _ => rfl
theorem Same.bind {x : Reading α} {x'} {f : α → Reading β} {f'} (a : Same h x x') (b : ∀ v, Same h (f v) (f' v)) :
    Same h (x >>= f) (x' >>= f') := fun file => by
  rw [Reading.at_bind, FlashProve.Compiler.Reading.at_bind, a]; exact congrArg _ (funext fun r => b _ _)
theorem Same.read (n) : Same h (Statements.read n) (FlashProve.Compiler.read n) := fun file => by
  rw [Reading.at_read, FlashProve.Compiler.Reading.at_read]
theorem Same.guard {p : Prop} {i j : Decidable p} : Same h (@_root_.guard _ _ p i) (@_root_.guard _ _ p j) := fun file => by
  rw [Reading.at_guard, FlashProve.Compiler.Reading.at_guard]; congr
theorem Same.lift {x : DeterministicAlgorithm α} {x' : VerifiableInference.DeterministicOracleAlgorithm α}
    (e : x.evaluate h = x'.evaluate h) : Same h (liftM x) (liftM x') := fun file => by
  rw [Reading.at_liftM, FlashProve.Compiler.Reading.at_liftM, e]
theorem Same.mapM {f : α → Reading β} {f'} (b : ∀ v, Same h (f v) (f' v)) (l : List α) : Same h (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact .ret _
  | cons a l ih => rw [List.mapM_cons, List.mapM_cons]; exact (b a).bind fun _ => ih.bind fun _ => .ret _
theorem Same.ite {p q : Prop} {i : Decidable p} {j : Decidable q} {x y : Reading α} {x' y'} (e : p ↔ q)
    (a : Same h x x') (b : Same h y y') : Same h (@_root_.ite _ p i x y) (@_root_.ite _ q j x' y') := by
  by_cases c : p
  · rwa [if_pos c, if_pos (e.1 c)]
  · rwa [if_neg c, if_neg (mt e.2 c)]

theorem leafHash_eq (rule : LeafRule) (place salt content) :
    (rule.hash place salt content).evaluate h = (rule.toSrc.hash place salt content).evaluate h := by
  cases rule with
  | salted tree =>
    simp only [LeafRule.hash, LeafRule.toSrc, FlashProve.Compiler.LeafRule.hash, Bool.false_eq_true, if_false, List.append_nil]; rfl
  | whole => rfl
  | parts count =>
    simp only [LeafRule.hash, LeafRule.toSrc, FlashProve.Compiler.LeafRule.hash, DeterministicAlgorithm.evaluate_bind,
      DeterministicAlgorithm.evaluate_mapM, Src.evaluate_bind, FlashProve.Compiler.evaluate_mapM]; rfl

theorem climb_same (height width known) : Same h (climb height width known) (FlashProve.Compiler.climb height width known) := by
  induction height generalizing width known with
  | zero => exact .ret _
  | succ n ih =>
    unfold climb FlashProve.Compiler.climb
    exact .bind (.mapM (fun _ => .bind (.read _) fun _ => .ret _) _) fun _ =>
      .bind (.mapM (fun _ => .ite Iff.rfl (.bind (.lift rfl) fun _ => .ret _) (.ret _)) _) fun _ => ih _ _

theorem checkPaths_same (leaves root digests) : Same h (checkPaths leaves root digests) (FlashProve.Compiler.checkPaths leaves root digests) :=
  .bind .guard fun _ => .bind (climb_same _ _ _) fun _ => .guard

theorem climbFours_same (known) : Same h (climbFours known) (FlashProve.Compiler.climbFours known) := by
  unfold climbFours FlashProve.Compiler.climbFours
  exact .bind (.mapM (fun _ => .bind (.read _) fun _ => .ret _) _) fun _ => .mapM (fun _ => .bind (.lift rfl) fun _ => .ret _) _

theorem inFours_iff (format : OracleFormat) : format.InFours ↔ format.toShape.InFours := by
  obtain ⟨a, b, _ | _ | _⟩ := format <;>
    simp [OracleFormat.InFours, FlashProve.Compiler.TreeShape.InFours, OracleFormat.toShape, LeafRule.fours]

theorem opening_same (format : OracleFormat) (root places) : Same h (format.opening root places) (format.toShape.opening root places) := by
  unfold OracleFormat.opening FlashProve.Compiler.TreeShape.opening FlashProve.Compiler.TreeShape.checkLeaves
  refine .bind (.mapM (fun _ => .bind ?_ fun _ => .bind (.read _) fun _ => .bind (.lift (leafHash_eq ..)) fun _ => .ret _) _) fun leaves => ?_
  · obtain ⟨a, b, _ | _ | _⟩ := format <;> exact .read _
  · dsimp only
    by_cases c : format.InFours
    · rw [if_pos c, if_pos ((inFours_iff _).1 c), bind_assoc]
      exact .bind (climbFours_same _) fun _ => .bind (checkPaths_same _ _ _) fun _ => .ret _
    · rw [if_neg c, if_neg (mt (inFours_iff _).2 c)]
      exact .bind (checkPaths_same _ _ _) fun _ => .ret _

theorem chain_eq (state label data) : (FlashProve.Compiler.chain state label data).evaluate h = ((chain state label data).evaluate h).toSrc := rfl

theorem flush_eq (t : Transcript) : t.toSrc.flush.evaluate h = (t.flush.evaluate h).toSrc := by
  obtain ⟨s, _ | _⟩ := t <;> rfl

theorem absorb_eq (t : Transcript) (label data) : (t.toSrc.absorb label data).evaluate h = ((t.absorb label data).evaluate h).toSrc := by
  obtain ⟨s, _ | _⟩ := t <;> rfl

theorem coins_eq (state count file) :
    FlashProve.Compiler.Reading.at h (((List.range count).map FlashProve.Compiler.Cell.place).mapM fun cell =>
      liftM (FlashProve.Compiler.Cell.value state cell)) file = some ((coinsFrom state count).evaluate h, file) := by
  rw [coinsFrom, DeterministicAlgorithm.evaluate_mapM,
    FlashProve.Compiler.Reading.at_mapM_of h file _ _ fun _ _ => FlashProve.Compiler.Reading.at_liftM .., List.map_map]; rfl

theorem number_eq : FlashProve.Compiler.number = number := number_eq_old.symm
theorem tagged_eq : FlashProve.Compiler.tagged = tagged := rfl
theorem littleEndian_eq : FlashProve.Compiler.littleEndian = littleEndian := rfl
theorem digestBytes_eq : FlashProve.Compiler.digestBytes = digestBytes := rfl
theorem wordBytes_eq : FlashProve.Compiler.wordBytes = wordBytes := rfl
theorem hash_eq (x) : (FlashProve.Compiler.hash x).evaluate h = (Statements.hash x).evaluate h := rfl
theorem state_eq (t : Transcript) : t.toSrc.state = t.state := rfl
theorem ite_bind (c : Prop) [Decidable c] (a : α) (f : α → Option β) : (if c then some a else none).bind f = if c then f a else none := by
  split <;> rfl

/-- Evaluates the checks and readings of both sides. -/
macro "at_simp" "[" more:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Check.at_pure, Check.at_failure, Check.at_bind, Check.at_liftM, Check.at_guard,
    Reading.at_pure, Reading.at_failure, Reading.at_bind, Reading.at_liftM, Reading.at_guard, Reading.at_whole, Same.read _ _,
    FlashProve.Compiler.Check.at_pure, FlashProve.Compiler.Check.at_failure, FlashProve.Compiler.Check.at_bind,
    FlashProve.Compiler.Check.at_liftM, FlashProve.Compiler.Check.at_guard,
    FlashProve.Compiler.Reading.at_pure, FlashProve.Compiler.Reading.at_failure, FlashProve.Compiler.Reading.at_bind,
    FlashProve.Compiler.Reading.at_liftM, FlashProve.Compiler.Reading.at_guard, FlashProve.Compiler.Reading.at_whole,
    Option.bind_some, Option.bind_none, Option.bind_assoc, number_eq, tagged_eq, littleEndian_eq, digestBytes_eq, wordBytes_eq, hash_eq,
    $more,*])

/-- The run of a verifier is the implementation's. The implementation may know one more oracle, which the verifier avoids. -/
theorem run_eq (out : α → β) (spare : Option ℕ) (v : Verifier α) (avoids : ∀ name ∈ spare, v.Avoids name)
    (t : Transcript) (roots : List (ℕ × OracleFormat × Bytes)) (roots' : List (ℕ × FlashProve.Compiler.TreeShape × Bytes))
    (same : ∀ name, spare ≠ some name → roots'.lookup name = (roots.lookup name).map fun x => (x.1.toShape, x.2)) (file) :
    FlashProve.Compiler.Reading.at h ((v.toRounds out).run t.toSrc roots') file =
      (Reading.at h (v.run t roots) file).bind fun r => some (out r.1.1, r.2) := by
  induction v generalizing t roots roots' file with
  | accept => rfl
  | reject => rfl
  | message n next ih =>
    at_simp [Verifier.toRounds, Verifier.run, FlashProve.Compiler.Rounds.run]
    exact congrArg _ (funext fun r => ih _ (fun n m => avoids n m _) ⟨_, _⟩ _ _ same _)
  | oracle name format next ih =>
    at_simp [Verifier.toRounds, Verifier.run, FlashProve.Compiler.Rounds.run, absorb_eq]
    refine congrArg _ (funext fun r => ih avoids _ _ _ (fun n ne => ?_) _)
    simp only [List.lookup_cons]; cases n == name; exacts [same n ne, rfl]
  | toss work count next ih =>
    have ih := fun c t file => ih c (fun n m => avoids n m _) t _ _ same file
    by_cases c : work = 0
    · at_simp [Verifier.toRounds, Verifier.run, if_pos c, FlashProve.Compiler.Rounds.run, absorb_eq, flush_eq, coins_eq, state_eq, ih]
    · at_simp [Verifier.toRounds, Verifier.run, if_neg c, FlashProve.Compiler.Rounds.run, absorb_eq, flush_eq, coins_eq, state_eq, ih]
      rfl
  | query name places next ih =>
    have ih := fun c t file => ih c (fun n m => (avoids n m).2 _) t _ _ same file
    have := same name fun e => (avoids name e).1 rfl
    simp only [Verifier.toRounds, Verifier.run, FlashProve.Compiler.Rounds.run, List.mapM_cons, List.mapM_nil, this]
    obtain _ | ⟨format, root⟩ := roots.lookup name
    · at_simp [Option.map_none]
    · at_simp [Option.map_some, opening_same _ _ _ _, Bool.false_eq_true, if_false, flush_eq, List.headD_cons, ih]

theorem levelAbove_eq : ∀ l, (levelAbove l).evaluate h = (FlashProve.Compiler.levelAbove l).evaluate h
  | [] | [_] => rfl
  | a :: b :: rest => by
    simp only [levelAbove, FlashProve.Compiler.levelAbove, DeterministicAlgorithm.evaluate_bind, Src.evaluate_bind, levelAbove_eq rest]; rfl

theorem levelOfFours_eq : ∀ l, (levelOfFours l).evaluate h = (FlashProve.Compiler.levelOfFours l).evaluate h
  | [] | [_] | [_, _] | [_, _, _] => rfl
  | a :: b :: c :: d :: rest => by
    simp only [levelOfFours, FlashProve.Compiler.levelOfFours, DeterministicAlgorithm.evaluate_bind, Src.evaluate_bind, levelOfFours_eq rest]; rfl

theorem levelOfFours_length : ∀ l : List Bytes, ((levelOfFours l).evaluate h).length = l.length / 4
  | [] | [_] | [_, _] | [_, _, _] => by simp [levelOfFours]
  | a :: b :: c :: d :: rest => by
    simp only [levelOfFours, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, List.length_cons, levelOfFours_length rest]; omega

theorem over_root (digests : List Bytes) :
    ((Tree.over digests).evaluate h).root = (FlashProve.Compiler.rootAbove (Nat.clog 2 digests.length) digests).evaluate h := by
  have (l : List ℕ) (below : List (List Bytes)) :
      (((l.foldlM (fun below _ => do pure (below ++ [← levelAbove (below.getLastD [])])) below :
        DeterministicAlgorithm _).evaluate h).getLastD []).headD (littleEndian 32 0) =
      (FlashProve.Compiler.rootAbove l.length (below.getLastD [])).evaluate h := by
    induction l generalizing below with
    | nil => rfl
    | cons a l ih =>
      simp only [List.foldlM_cons, DeterministicAlgorithm.evaluate_bind, ih, DeterministicAlgorithm.evaluate_pure, List.length_cons,
        FlashProve.Compiler.rootAbove, Src.evaluate_bind, List.getLastD_concat, levelAbove_eq]
  simp only [Statements.Tree.over, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, this, List.length_range]; rfl

theorem build_root (format : OracleFormat) (salt symbol : ℕ → Bytes) (leaf : ℕ → Bytes × Bytes)
    (same : ∀ place < format.symbols, leaf place = (salt place, symbol place)) :
    ((format.build salt symbol).evaluate h).root = (format.toShape.root leaf).evaluate h := by
  have e : (List.range format.toShape.leaves).map (fun place => (format.toShape.rule.hash place (leaf place).1 (leaf place).2).evaluate h) =
      (List.range format.symbols).map fun place => (format.rule.hash place (salt place) (symbol place)).evaluate h :=
    List.map_congr_left fun place m => by rw [same place (List.mem_range.1 m), leafHash_eq]; rfl
  unfold OracleFormat.build FlashProve.Compiler.TreeShape.root
  by_cases c : format.InFours
  · simp only [if_pos c, if_pos ((inFours_iff _).1 c), DeterministicAlgorithm.evaluate_bind, Src.evaluate_bind, DeterministicAlgorithm.evaluate_mapM,
      FlashProve.Compiler.evaluate_mapM, e, DeterministicAlgorithm.evaluate_pure, over_root, levelOfFours_length, ← levelOfFours_eq,
      List.length_map, List.length_range]; rfl
  · simp only [if_neg c, if_neg (mt (inFours_iff _).2 c), DeterministicAlgorithm.evaluate_bind, Src.evaluate_bind, DeterministicAlgorithm.evaluate_mapM,
      FlashProve.Compiler.evaluate_mapM, e, DeterministicAlgorithm.evaluate_pure, over_root, List.length_map, List.length_range]; rfl

/-- The rounds never query the oracle of this name. -/
def Avoids (name : ℕ) : FlashProve.Compiler.Rounds ℕ α → Prop
  | .accept _ | .reject => True
  | .message _ next => ∀ m, Avoids name (next m)
  | .coins _ next | .draw _ next => ∀ c, Avoids name (next c)
  | .oracle _ _ next | .work _ next => Avoids name next
  | .query names _ _ next => name ∉ names ∧ ∀ found, Avoids name (next found)

theorem avoids_dress {w : FlashProve.Iop.Verifier ℕ β} {name} (a : w.Avoids name) (layout i j k) : Avoids name (w.dress layout i j k) := by
  induction w generalizing i j k with
  | accept | reject => trivial
  | message n next ih => exact fun m => ih m (a m) _ _ _
  | oracle _ _ _ ih => exact ih a.2 _ _ _
  | toss n next ih =>
    simp only [FlashProve.Iop.Verifier.dress]
    split <;> cases layout.cells j <;> exact fun c => ih c (a c) _ _ _
  | query _ _ _ ih => exact ⟨a.1, fun f => ih f (a.2 f) _ _ _⟩

theorem avoids_toRounds {v : Verifier α} {out : α → β} {name} (a : Avoids name (v.toRounds out)) : v.Avoids name := by
  induction v with
  | accept | reject => trivial
  | message n next ih => exact fun m => ih m (a m)
  | oracle _ _ _ ih => exact ih a
  | toss work n next ih =>
    simp only [Verifier.toRounds] at a
    split at a <;> exact fun c => ih c (a c)
  | query _ _ _ ih => exact ⟨fun e => a.1 (e ▸ List.mem_singleton_self _), fun f => ih f (a.2 [f])⟩

end Proofs.Compiler
