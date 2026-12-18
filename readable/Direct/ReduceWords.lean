-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The first step for words. -/
import Direct.FirstStep
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Sumcheck
open KL Finset
attribute [local irreducible] prime
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {sheet : Sheet} {x : Opening.V}
local notation "c" => cardCount

theorem sum_at {α β} [Inhabited β] (l : List α) (f : α → β) (g : β → Option α → ℕ → F) :
    ∑ n ∈ range (l.map f).length, g (l.map f)[n]! l[n]? n = (l.zipIdx.map fun q => g (f q.1) q.1 q.2).sum := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    simp only [List.length_map, List.length_append, List.length_singleton, sum_range_succ, List.zipIdx_append, List.map_append, List.sum_append, ← ih]
    exact congrArg₂ _ (sum_congr rfl fun n m => by simp [List.getElem?_append_left, mem_range.1 m]) (by simp)
/-- The operand of one term. -/
def wordRows (μ : Meanings) (q : Words × WordTerm.V) : Values := wordOperand [q] μ 0
abbrev wordSummands (first : ℕ) (pairs : List (Words × WordTerm.V)) := pairs.map fun q => Words.summand.V q.1 c first q.2
variable {first : ℕ} {pairs : List (Words × WordTerm.V)} {w : Words} {t : WordTerm.V}
theorem value_word (h : t.onPlace.shape.length ∈ [1, 2]) : (Words.summand.V w c first t).value (fun _ => wordRows μ (w, t)) = t.worth μ w := by
  simp only [WordTerm.V.worth, sum_range_mul]
  rcases (by simpa using h : _ ∨ _) with e | e <;> cases g : t.onCard <;>
    simp [Summand.V.value, Words.summand.V, e, g, wordRows, wordOperand, mul_sum, mul_assoc, List.range_succ]
theorem value_words (h : ∀ q ∈ pairs, q.2.onPlace.shape.length ∈ [1, 2]) :
    valueAll (wordSummands first pairs) (fun n _ => wordOperand pairs μ n) = (pairs.map fun q => q.2.worth μ q.1).sum := by
  refine (sum_at pairs _ fun (z : Summand.V) q _ => z.value fun _ l => q.elim 0 (wordRows μ · l)).trans ?_
  conv_rhs => rw [← List.zipIdx_map_fst 0 pairs, List.map_map]
  exact congrArg _ (List.map_congr_left fun q m => value_word (h _ (List.fst_mem_of_mem_zipIdx m)))
/-- What is owed for one term. -/
def wordOwed (μ : Meanings) (q : Words × WordTerm.V) (y : Reduced.V) : F := Reduced.coef.V y 0 * ∑ card ∈ range c, ∑ row ∈ range q.1.rows,
  ∑ i ∈ range q.1.run, wordRows μ q [card, row, i] * (Reduced.eq.V y 0 card * (Reduced.eq.V y 1 row * Reduced.eq.V y 2 i))
theorem owed_words {left : List Reduced.V} (len : pairs.length = left.length) :
    owedAll (wordSummands first pairs) (fun n _ => wordOperand pairs μ n) left = (pairs.zipWith (wordOwed μ) left).sum := by
  refine (sum_at pairs _ fun z q n => left[n]!.owed z fun _ l => q.elim 0 (wordRows μ · l)).trans (congrArg _ (List.ext_getElem (by simp [len]) fun n a b => ?_))
  have : n < left.length := by simpa [len] using a
  simp [this, Reduced.V.owed, wordOwed, Words.summand.V, Summand.V.under, Summand.V.sizes]
/-- The weights of an array of words on a card's share of a row. -/
def wordPiece (z : Words × List WordTerm.V × List Reduced.V) (e : ℕ → F) : F := ∑ i ∈ range z.1.run, ∑ j ∈ range z.1.width,
  Reduced.eq.V z.2.2[0]! 2 i * (z.2.1.zipWith (fun t r => Reduced.coef.V r 0 * t.onWord [j]) z.2.2).sum * e (z.1.first + z.1.width * i + j)
/-- All terms end with the same weights on cards and rows, and those of an array on places. -/
def Ends (E : ℕ → ℕ → ℕ → F) (w : Words) (y : Reduced.V) : Prop := (∀ i < c, Reduced.eq.V y 0 i = E 0 c i) ∧
  (∀ i < w.rows, Reduced.eq.V y 1 i = E 1 w.rows i) ∧ ∀ i < w.run, Reduced.eq.V y 2 i = E 2 w.run i
theorem Moved.ends {r left} (h : Moved (wordSummands first pairs) r left) : ∃ E, List.Forall₂ (Ends E ·.1) pairs left :=
  ⟨fun a n => eqOn (pointOf r) [r.length - log2 c, first, 0][a]! (log2 n), (List.forall₂_map_left_iff.1 h.left).imp fun _ _ k =>
    ⟨(k.1.byCard rfl rfl (a := 0) (by decide : 0 < 3)).2, (k.1.byCard rfl rfl (a := 1) (by decide : 1 < 3)).2, (k.1.byCard rfl rfl (a := 2) (by decide : 2 < 3)).2⟩⟩
section
variable [Decoding] {z : Oracle.V} {E : ℕ → ℕ → ℕ → F}
theorem owed_array {ts rs} (value : μ w.key = w.value z) (h : List.Forall₂ (fun _ => Ends E w) ts rs) :
    ((ts.map (w, ·)).zipWith (wordOwed μ) rs).sum = ∑ row ∈ range w.rows, E 1 w.rows row * ∑ card ∈ range c, E 0 c card * wordPiece (w, ts, rs) (z.share card row) := by
  suffices ∀ g : ℕ → F, (∀ i < w.run, rs ≠ [] → g i = E 2 w.run i) → _ = ∑ row ∈ range w.rows, E 1 w.rows row * ∑ card ∈ range c, E 0 c card * ∑ i ∈ range w.run,
      ∑ j ∈ range w.width, g i * (ts.zipWith (fun t r => Reduced.coef.V r 0 * t.onWord [j]) rs).sum * z.share card row (w.first + w.width * i + j) from
    this _ fun i m n => by cases h; exacts [absurd rfl n, ‹Ends ..›.2.2 i m]
  intro g same
  induction h with
  | nil => simp
  | @cons t y _ _ k _ ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, mul_add, add_mul, sum_add_distrib]
    refine congrArg₂ _ ?_ (ih fun i m _ => same i m nofun)
    simp only [wordOwed, mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun row a => sum_congr rfl fun card b => sum_congr rfl fun i d => ?_
    rw [mem_range] at a b d
    rw [k.1 _ b, k.2.1 _ a, k.2.2 _ d, same i d nofun]
    simp [wordRows, wordOperand, value, Words.value, Nat.mul_add_div (Nat.zero_lt_of_lt d), Nat.div_eq_of_lt d, Nat.mod_eq_of_lt d, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
variable {all : List Words} (T : Words → List WordTerm.V)
abbrev wordPairs (all : List Words) := (all.zip (all.map T)).flatMap fun q => q.2.map (q.1, ·)
abbrev wordPieces (all : List Words) (left : List Reduced.V) (e : ℕ → F) : F :=
  ((all.zip ((all.map T).zip (((all.map T).map List.length).splitLengths left))).map (wordPiece · e)).sum
theorem owed_arrays {left} (value : ∀ w ∈ all, w.rows = z.rows ∧ μ w.key = w.value z) (h : List.Forall₂ (Ends E ·.1) (wordPairs T all) left) :
    ((wordPairs T all).zipWith (wordOwed μ) left).sum =
      ∑ row ∈ range z.rows, E 1 z.rows row * ∑ card ∈ range c, E 0 c card * wordPieces T all left (z.share card row) := by
  induction all generalizing left with
  | nil => simp [wordPieces, wordPairs]
  | cons w all ih =>
    obtain ⟨v, value⟩ := List.forall_mem_cons.1 value
    simp only [wordPairs, wordPieces, List.map_cons, List.zip_cons_cons, List.flatMap_cons, List.splitLengths_cons, List.sum_cons, mul_add, sum_add_distrib] at h ⊢
    have a := List.forall₂_take (T w).length h; have b := List.forall₂_drop (T w).length h
    rw [List.take_left' (List.length_map _)] at a; rw [List.drop_left' (List.length_map _)] at b
    conv_lhs => rw [← List.take_append_drop (T w).length left, List.zipWith_append a.length_eq, List.sum_append]
    exact congrArg₂ _ (v.1 ▸ owed_array v.2 (List.forall₂_map_left_iff.1 a :)) (ih value b)
/-- **After the move**, the terms are those of the opening. -/
theorem owed_opening {r left} (some : ∀ w ∈ all, T w ≠ []) (value : ∀ w ∈ all, w.rows = x.oracle.rows ∧ μ w.key = w.value x.oracle)
    (h : Moved (wordSummands first (wordPairs T all)) r left) : owedAll (wordSummands first (wordPairs T all)) (fun n _ => wordOperand (wordPairs T all) μ n) left =
      Opening.V.worth { x with onCard := Reduced.eq.V left[0]! 0, b := wordPieces T all left, onRows := [(x.oracle.rows, Reduced.eq.V left[0]! 1)] } := by
  obtain ⟨E, ends⟩ := h.ends
  rw [owed_words ends.length_eq, owed_arrays T value ends]
  simp only [Opening.V.worth, Opening.V.rowValue, List.map_singleton, List.sum_singleton]
  cases all with
  | nil => simp [wordPieces]
  | cons w all =>
    obtain ⟨t, ts, e⟩ := List.exists_cons_of_ne_nil (some w (.head _))
    simp only [wordPairs, List.map_cons, List.zip_cons_cons, List.flatMap_cons, e, List.cons_append] at ends
    obtain _ | ⟨k, -⟩ := ends
    exact sum_congr rfl fun row a => congrArg₂ _ ((value w (.head _)).1 ▸ k.2.1 row ((value w (.head _)).1 ▸ mem_range.1 a :)).symm
      (sum_congr rfl fun card b => congrArg (· * _) (k.1 card (mem_range.1 b)).symm)
end
variable {all : List Words} (T : Words → List WordTerm.V)
theorem value_arrays (h : ∀ w ∈ all, ∀ t ∈ T w, t.onPlace.shape.length ∈ [1, 2]) : valueAll (wordSummands first (wordPairs T all))
    (fun n _ => wordOperand (wordPairs T all) μ n) = (all.map fun w => ((T w).map (·.worth μ w)).sum).sum := by
  have e : wordPairs T all = all.flatMap fun w => (T w).map (w, ·) := by clear h; induction all <;> simp_all [wordPairs]
  rw [value_words (e ▸ List.forall_mem_flatMap.2 fun w m => List.forall_mem_map.2 (h w m)), e]
  clear e h; induction all <;> simp_all [Function.comp_def]
theorem weighs_pieces {n left} (h : ∀ w ∈ all, w.first + w.width * w.run ≤ n) : Weighs n (wordPieces T all left) := by
  refine ⟨fun k => wordPieces T all left fun i => if k = i then 1 else 0, fun e => ?_⟩
  unfold wordPieces
  generalize (all.map T).zip _ = l
  induction all generalizing l with
  | nil => simp
  | cons w all ih =>
    obtain _ | ⟨q, l⟩ := l; · simp
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
    refine congrArg₂ _ ?_ (ih (fun w m => h w (.tail _ m)) l)
    simp only [wordPiece, sum_mul _ _ (e _), mul_assoc]
    symm; rw [sum_comm]; refine sum_congr rfl fun i a => ?_
    rw [sum_comm]; refine sum_congr rfl fun j b => ?_
    rw [← mul_sum, ← mul_sum, sum_tied (by have := h w (.head _); rw [mem_range] at a b; nlinarith)]

variable (all x) in
abbrev wordStep : List Summand.V × (List Reduced.V → StateT Oracles.V V Unit) := (wordSummands ((all.map (log2 ·.run)).foldl max 0) (wordPairs T all),
  fun left => Opening.valued.V x (Reduced.eq.V left[0]! 0) (wordPieces T all left) [(x.oracle.rows, Reduced.eq.V left[0]! 1)])
theorem mapM_still {α β} {f : α → StateT Oracles.V V β} {g} (h : ∀ a, f a o = pure (g a, o)) (l : List α) : l.mapM f o = pure (l.map g, o) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons]; show f a o >>= _ = _; rw [h]; show l.mapM f o >>= _ = _; rw [ih]; rfl
theorem reduceWords_eq : let T (w : Words) := o.words[w.number]!.1.toList; reduceWords.V all x o = (do
    V.require (∀ w ∈ all, T w ≠ []); V.ghost (Mind.wordOperands (wordPairs T all)); pure (wordStep x all T, o)) := by
  intro T
  show List.mapM (m := StateT _ V) _ all o >>= _ = _
  rw [mapM_still (g := T) fun _ => rfl]
  refine congrArg₂ (fun p (y : List Reduced.V → StateT Oracles.V V Unit) => do
    V.require p; V.ghost (Mind.wordOperands (wordPairs T all)); pure (((wordStep x all T).1, y), o)) ?_ (funext fun left => funext fun o => ?_)
  · simp
  show List.mapM (m := StateT _ V) _ _ o >>= _ = _
  rw [mapM_still (g := wordPiece) fun z => ?_]
  · exact congrArg (Opening.valued.V x _ · _ o) (funext fun e => by rw [List.map_map]; rfl)
  refine congrArg (fun y : (ℕ → F) → F => (pure (y, o) : V _)) (funext fun e => sum_congr rfl fun i _ => sum_congr rfl fun j m => ?_)
  simp [mem_range.1 m]
theorem room_words (pos : 0 < c) {n} (h : c * (w.first + w.width * w.run) ≤ n) : w.first + w.width * w.run ≤ n / c :=
  (Nat.le_div_iff_mul_le pos).2 (mul_comm c _ ▸ h)
theorem hands_reduceWords (started : Started x s) (h : ∀ w ∈ all, w.rows = x.oracle.rows ∧ μ w.key = w.value x.oracle ∧
    c * (w.first + w.width * w.run) ≤ x.oracle.code.length ∧ ∀ t ∈ o.words[w.number]!.1, t.onPlace.shape.length ∈ [1, 2]) :
    Hands (reduceWords.V all x) μ o s (all.map fun w => (o.words[w.number]!.1.toList.map (·.worth μ w)).sum).sum 0 fun _ => True := by
  intro r fine
  rw [wpS, wp_state, reduceWords_eq]
  refine wp_bind (wp_require fun some => wp_bind (wp_ghost (wp_pure ⟨fun n _ => wordOperand (wordPairs (o.words[·.number]!.1.toList) all) μ n, 0, 0,
    later_refl, fine, ⟨rfl, fun _ y m _ => ⟨_, m⟩⟩, ⟨nofun, fun μ' o' s' l k left moved _ r' fine' => ?_⟩,
    fun g => ?_, fun _ _ _ => ⟨sub_self _, trivial⟩⟩)))
  swap; · rwa [value_arrays _ fun w m t u => (h w m).2.2.2 t (Array.mem_def.2 u), sub_zero] at g
  exact spec_valued ⟨started.1, started.2, started.3.1, started.3.2.trans_le (Nat.mul_le_mul_left 2 (count_le fine (l.keeps · · |>.1)))⟩
    (weighs_pieces _ fun w m => room_words fine.state.2.1 (h w m).2.2.1) (fun _ => owed_opening _ some (fun w m => ⟨(h w m).1, (h w m).2.1⟩) moved) r' fine'
end Readable.Direct.Sumcheck
