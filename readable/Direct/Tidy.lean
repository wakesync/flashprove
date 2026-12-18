-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The form of a program: numbers are new, and each step reads what earlier ones have shown. -/
import Protocol.Key
namespace Readable
open KL List
/-- What a program finds: shown arrays, oracles with their sizes, and the readers' arrays. -/
structure Start where
  (shown : List ℕ) (oracles : List (ℕ × ℕ × ℕ)) (brought : List ℕ)
def Step.writes : Step → List ℕ | .draw => [] | .send id _ | .commit id .. | .query id .. | .define id .. | .ghost id _ => [id]
def Step.shows : Step → List ℕ | .commit .. | .ghost _ (.such _ _ []) => [] | x => x.writes
def Step.oracle : Step → List (ℕ × ℕ × ℕ) | .commit id n rows _ => [(id, n, rows)] | _ => []
def Step.isDraw : Step → Bool | .draw => true | _ => false
def Step.opensIndex : Step → Bool | .query _ o .. => o = indexWord | _ => false
def Step.clears (clear : Bool) : Step → Bool | .send .. => false | .define .. | .ghost .. => clear | _ => true
def draws (l : List Step) : ℕ := l.countP (·.isDraw)
def madeBy (ts : List Toss) (r : ℕ) : List (ℕ × Made) := (ts.take r).flatMap (·.made.toList.map fun q => (q.1, q.2.2))
/-- All that is shown behind these steps. -/
def seenBy (S : List ℕ) (ts : List Toss) (l : List Step) : List ℕ := S ++ l.flatMap (·.shows) ++ (madeBy ts (draws l)).map (·.1)
def Step.Ok (S : List ℕ) (O : List (ℕ × ℕ × ℕ)) (ts : List Toss) (pre : List Step) : Step → Prop
  | .draw | .send .. | .ghost _ (.such _ _ []) => True
  | .commit _ n rows _ => 0 < n ∧ n ≤ 2 ^ 35 ∧ 0 < rows
  | .query _ o M s i r => (o, i + 1, r + 1) ∈ O ++ pre.flatMap (·.oracle) ∧ ∃ how, (M, how) ∈ madeBy ts (draws pre) ∧ .oneHot M (s + 1) (i + 1) ∈ how.facts M ∧
      (o = indexWord → how = .spots (i + 1) (s + 1) ∧ pre.foldl Step.clears true ∧ ¬pre.any (·.opensIndex))
  | .define _ vs body => ids body ⊆ seenBy S ts pre ∧ closedIn (draws pre) vs [] body ∧ vs.Nodup
  | .ghost id g => ((Fact.is id g).told (· ⊆ seenBy S ts pre)).isSome
def Walk (S : List ℕ) (O : List (ℕ × ℕ × ℕ)) (ts : List Toss) : (pre post : List Step) → Prop
  | _, [] => True
  | pre, x :: l => x.Ok S O ts pre ∧ Walk S O ts (pre ++ [x]) l
def Toss.Ok (t : Toss) : Prop := let counts := t.runs.toList.map (·.1)
  t.work ≤ 32 ∧ counts.sum < 2 ^ 60 + (if t.runs.toList.all (·.2 matches .strings _) then 0 else 1) ∧ ∀ q ∈ t.made.toList, q.2.1 < counts.length ∧ q.2.2.fits (counts.getD q.2.1 0) ∧ (∀ g, q.2.2.two = .far g → g = 3) ∧ ¬q.2.2 matches .matrix ..
/-- Numbers of picks, steps and drawn arrays; of listed arrays. -/
def Numbered (i : ℕ) : Prop := 13 ≤ i ∧ i ≠ 14 ∧ i < 2 ^ 24 ∨ 2 ^ 24 + 2 ^ 21 ≤ i ∧ i < 2 ^ 34 ∨ 2 ^ 44 ≤ i ∧ i % 16 = 0
def IsListed (i : ℕ) : Prop := 2 ^ 44 ≤ i ∧ i % 16 = 8
/-- These points are made behind the pick of the copy's rows. -/
def Tied (l : List Step) (ts : List Toss) (z : ℕ) : Prop := ∃ pre post, l = pre ++ post ∧ 13 ∈ pre.flatMap (·.writes) ∧ (z, .points) ∈ madeBy (ts.drop (draws pre)) ts.length
namespace Program
variable (B : Start) (P : Program)
def base : List ℕ := P.drawn.map (·.1) ++ P.data.map (·.1)
def definitions : List Step := P.index.elim [] (·.2.dropLast)
def written : List ℕ := P.drawn.map (·.1) ++ (P.definitions ++ P.steps).flatMap (·.writes) ++ (madeBy P.tosses P.tosses.length).map (·.1)
def oracles : List (ℕ × ℕ × ℕ) := B.oracles ++ P.index.toList.map fun q => (indexWord, q.1, (indexSizes q.2).2)
def found : List ℕ := B.shown ++ P.base ++ P.index.toList.map fun _ => indexAns
def visible : List ℕ := seenBy (P.found B) P.tosses P.steps
structure Tidy : Prop where
  walk : Walk (P.found B) (P.oracles B) P.tosses [] P.steps
  tossed : draws P.steps = P.tosses.length ∧ ∀ t ∈ P.tosses, t.Ok
  new : P.written.Nodup ∧ ∀ i ∈ P.written, Numbered i
  listed : (P.data.map (·.1)).Nodup ∧ ∀ q ∈ P.data, IsListed q.1
  checks : ∀ c ∈ P.checks, c.pending = [] ∧ ids c.terms ⊆ P.visible B ++ B.brought ∧ ∀ k ∈ KL.names c.terms, k.1 < P.tosses.length
  index : ∀ q ∈ P.index, (0 < q.1 ∧ q.1 ≤ 2 ^ 35) ∧ q.2.all (· matches .define ..) ∧ (∃ c r body, q.2.getLast? = some (.define indexRows [c, r] body)) ∧
    ∃ few : List (ℕ × List ℕ × Main.Given), few ⊆ P.data ∧ few.length ≤ 16 ∧ (∀ x ∈ few, ¬x.2.2 matches .first _ | .depth _) ∧ Walk (P.drawn.map (·.1) ++ few.map (·.1)) [] [] [] q.2
def Ruled (rule : ℕ → Prop) : Prop := (∀ id n rows r, .commit id n rows r ∈ P.steps → rule r) ∧ P.circuit.bind (·.words) = none
end Program
def Committed.start (C : Committed) : Start := ⟨[dom, givenAns, givenZ] ++ C.commit.index.toList.map fun _ => indexZ, [(KL.given, C.symbols, C.rows + C.spare)], []⟩
def Key.start (K : Key) : Start := let word i (C : Committed) := (i, C.copySymbols, C.rows + C.spare)
  ⟨[dom, givenAns, givenZ, guardAns, guardZ] ++ K.batch.index.toList.map fun _ => indexZ, [word KL.given K.weights, word guardWord K.safeguard], K.batch.brought⟩
structure Committed.Tidy (C : Committed) : Prop where
  each : ∀ P ∈ [C.commit, C.link], P.Tidy C.start ∧ Tied P.steps P.tosses P.result.1 ∧ P.result.2 ∈ P.visible C.start ∧ P.drawn = [] ∧ P.Ruled (· = 0)
  link : C.link.data = [] ∧ C.link.index = none
  data : ∀ x ∈ C.commit.data, (¬x.2.2 matches .first _ | .depth _) ∧ ∀ f a b, x.2.2 = .digit f a b → b < 8
/-- **The form of a key's programs.** -/
structure Key.Tidy (K : Key) : Prop where
  (weights : K.weights.Tidy) (safeguard : K.safeguard.Tidy)
  batch : K.batch.Tidy K.start ∧ K.batch.Ruled (· ≠ 99)
  drawn : ∀ q ∈ K.batch.drawn, q.2.2 matches .matrix ..
  own : (K.batch.own.map (·.id)).Nodup ∧ ∀ x ∈ K.batch.own, 2 ^ 24 + 16 ≤ x.id ∧ x.id < 2 ^ 24 + 2 ^ 21

variable {S S' : List ℕ} {O O' : List (ℕ × ℕ × ℕ)} {ts ts' : List Toss} {l m pre pre' : List Step} {x : Step}
theorem seenBy_mono (a : S ⊆ S') (c : ∀ r, madeBy ts r ⊆ madeBy ts' r) : seenBy S ts l ⊆ seenBy S' ts' l := fun i m => by
  have := map_subset (·.1) (c (draws l)); simp only [seenBy, mem_append] at m ⊢; exact m.imp (.imp_left (a ·)) (this ·)
theorem told_mono {id g} (a : S ⊆ S') (h : ((Fact.is id g).told (· ⊆ S)).isSome) : ((Fact.is id g).told (· ⊆ S')).isSome := by
  simp only [Fact.told, Option.isSome_ite, decide_eq_true_eq] at h ⊢; exact ⟨h.1, h.2.1, Subset.trans h.2.2 a⟩
theorem Step.Ok.move (h : x.Ok S O ts pre) (a : seenBy S ts pre ⊆ seenBy S' ts' pre') (b : ∀ q ∈ O ++ pre.flatMap (·.oracle), (q.1 = indexWord → x.opensIndex) → q ∈ O' ++ pre'.flatMap (·.oracle))
    (c : madeBy ts (draws pre) ⊆ madeBy ts' (draws pre')) (d : draws pre ≤ draws pre')
    (e : x.opensIndex → pre'.foldl Step.clears true = pre.foldl Step.clears true ∧ pre'.any (·.opensIndex) = pre.any (·.opensIndex)) : x.Ok S' O' ts' pre' := by
  unfold Step.Ok at h ⊢; split at h <;> try exact h
  · exact ⟨b _ h.1 decide_eq_true, h.2.imp fun _ k => ⟨c k.1, k.2.1, fun o => by rw [(e (decide_eq_true o)).1, (e (decide_eq_true o)).2]; exact k.2.2 o⟩⟩
  · exact ⟨Subset.trans h.1 a, ⟨fun k n => (h.2.1.1 k n).imp_left (·.trans_le d), h.2.1.2⟩, h.2.2⟩
  · exact told_mono a h
theorem Walk.mono (a : S ⊆ S') (b : O ⊆ O') (c : ∀ r, madeBy ts r ⊆ madeBy ts' r) : ∀ {l pre}, Walk S O ts pre l → Walk S' O' ts' pre l
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨h.1.move (seenBy_mono a c) (fun _ n _ => mem_append.2 ((mem_append.1 n).imp_left (b ·))) (c _) le_rfl fun _ => ⟨rfl, rfl⟩, h.2.mono a b c⟩
theorem walk_append : ∀ {l pre}, Walk S O ts pre (l ++ m) ↔ Walk S O ts pre l ∧ Walk S O ts (pre ++ l) m
  | [], _ => by simp [Walk]
  | _ :: _, _ => by simp [Walk, walk_append, and_assoc]
theorem Walk.snoc (h : Walk S O ts [] l) (k : x.Ok S O ts l) : Walk S O ts [] (l ++ [x]) := walk_append.2 ⟨h, k, trivial⟩
theorem madeBy_le {r r'} (h : r ≤ r') : madeBy ts r ⊆ madeBy ts r' := fun _ m =>
  let ⟨t, a, b⟩ := mem_flatMap.1 m; mem_flatMap.2 ⟨t, take_subset_take_left _ h a, b⟩
theorem seenBy_append : seenBy S ts l ⊆ seenBy S ts (l ++ m) := fun i h => by
  have := map_subset (·.1) (madeBy_le (ts := ts) (show draws l ≤ draws (l ++ m) by simp [draws]))
  simp only [seenBy, mem_append, flatMap_append] at h ⊢; exact h.imp (.imp_right .inl) (this ·)
end Readable
