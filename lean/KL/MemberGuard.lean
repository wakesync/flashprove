-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberGuard.lean: members of the blocks of constraints have lawful values, from which blocks with the same bits are read. -/
import KL.BlockApart
import KL.ReadBits
namespace KL.Eval
open Finset Dsl Blocks
variable {K : Shelf} {E : Ends.Model} {X : Says.Facts} {ex tokens unit} {place : String → ℕ} {text : Constraints} {x : Values} {b : ℕ} {v : Value} {B : ConstraintSet}

/-! ## What the text fixes -/
def Shelf.tap (K : Shelf) (i : ℕ) : Tap := if i < K.depth then .layer i else .final
def Shelf.Like (K : Shelf) (v : Value) : Constraint → Constraint → Prop
  | .probe P, c => ∃ Q, c = .probe Q ∧ (Q.pool = P.pool ∧ Q.window = P.window ∧ Q.compare = P.compare) ∧ (∀ l ∈ K.lines (v.field "at"), Q.taps.map (·.1) = l.map K.tap) ∧
      (∀ t ∈ said (v.field "min_hits"), Q.min_hits = t) ∧ (∀ t ∈ said (v.field "threshold"), Q.threshold = t) ∧ (v.field "bias" ≠ .secret → Q.bias = none)
  | .question e l, c => ∃ m, c = .question e m ∧ m.length = l.length | .classifier e l, c => ∃ m, c = .classifier e m ∧ m.length = l.length | a, c => c = a
theorem list_eq {σ α} {f : α → Value} (h : ∀ a b, Admits σ (f a) (f b) → b = a) {l m : List α} (k : Admits σ (.list (l.map f)) (.list (m.map f))) : m = l := by
  rw [Admits] at k; obtain ⟨_, ⟨⟩, k⟩ := k
  induction l generalizing m with
  | nil => rw [List.map_nil, ItemsAdmit] at k; exact List.map_eq_nil_iff.1 k
  | cons a l ih => rw [List.map_cons, ItemsAdmit] at k; obtain ⟨_, _, e, p, q⟩ := k; obtain ⟨y, z, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e; rw [h _ _ p, ih q]
theorem like {σ c} (h : veiled v (K.item ⟨0, 0⟩ b v).written) (a : Admits σ v (Constraint.written c)) : K.Like v (K.item ⟨0, 0⟩ b v) c := by
  have i (n m : ℤ) : Admits σ (.int n) (.int m) ↔ m = n := by simp [Admits, IsConstant, Value.parts]
  have j (n : ℤ) (s) : ¬Admits σ (.int n) (.word s) := by simp [Admits, IsConstant, Value.parts]
  have w (s u) : Admits σ (.word s) u ↔ u = .word s := by simp [Admits]
  have lv {l m : List (Option ℕ)} := list_eq (σ := σ) (f := fun y : Option ℕ => y.elim (.word "any") (.int ·)) (l := l) (m := m) (by rintro (_ | _) (_ | _) <;> simp [i, j, w])
  have nd {n l n' l'} : Admits σ (.node n l) (.node n' l') ↔ n' = n ∧ FieldsAdmit σ l l' := by simp [Admits, and_assoc]
  have fc {k a l k' a' l'} : FieldsAdmit σ ((k, a) :: l) ((k', a') :: l') ↔ k' = k ∧ Admits σ a a' ∧ FieldsAdmit σ l l' := by simp [FieldsAdmit, and_assoc]
  have num (u : Value) (a z) (k : Admits σ (if u = .secret then .secret else .int ((said u).getD a)) (.int z)) : ∀ t ∈ said u, z = t := by unfold said at *; split at k <;> simp_all
  obtain e | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨d, e, k⟩ := item_cases K b v <;> rw [e] at h ⊢ <;> [skip; skip; skip; cases d] <;> (try simp [Constraint.name] at k) <;> replace a := (congrArg (Admits σ · _) (of_decide_eq_true h)).mp a <;> cases c <;>
    simp only [Constraint.written, Probe.written, Scored.written, List.map_cons, List.map_nil, nd, fc, FieldsAdmit.eq_1, List.mem_cons, String.reduceEq, List.not_mem_nil, or_false, false_or, or_true, true_or, and_false, and_true, true_and, false_and,
      if_true, if_false, i, j, w, Nat.cast_inj, reduceCtorEq, Value.atom.injEq, Atom.word.injEq] at a <;> simp only [Shelf.Like]
  · rename_i Q; obtain ⟨a, p, n, c, t, q, s⟩ := a
    refine ⟨_, rfl, ⟨?_, n, ?_⟩, fun l m => ?_, num _ _ _ c, num _ _ _ t, fun z => ?_⟩
    · revert p; cases Q.pool <;> cases Probe.pool _ <;> simp
    · revert q; cases Q.compare <;> cases Probe.compare _ <;> simp
    · rw [if_neg fun z => by simp [Shelf.lines, z] at m, Shelf.probe, m] at a
      refine list_eq (σ := σ) (f := fun | .layer i => .atom (.tap i) | .final => .word "final") (by rintro (_ | _) (_ | _) <;> simp [Admits]) ?_
      convert a using 2 <;> simp only [List.map_map, Option.getD_some] <;> congr 1 <;> funext y; exacts [by simp only [Function.comp, Shelf.tap]; split_ifs <;> rfl, by obtain ⟨_ | _, _⟩ := y <;> rfl]
    · simp only [Shelf.probe, if_neg z, Option.elim, w] at s; revert s; cases Q.bias <;> simp
  iterate 2 exact ⟨_, a.2 ▸ rfl, a.1⟩
  iterate 4 · clear * - a; revert a; casesm* Bool <;> simp +contextual [Admits]
  rename_i D D'; obtain ⟨_, _, _, _, _, p, q⟩ := a; have := lv p; have := lv q; clear p q h e i j w lv nd fc num; cases D; cases D'; simp_all

/-! ## Blocks with the same bits -/
/-- For models with this vocabulary, up to this width. -/
def ConstraintSet.Alike (vocab width : ℕ) (A B : ConstraintSet) : Prop := A.addedTokens = B.addedTokens ∧ ∀ (R : Run) (r : Request), R.d_model ≤ width → (∀ u ∈ r.text, u < vocab) → A.revealed R r = B.revealed R r ∧ (A.CorrectlyScored R r ↔ B.CorrectlyScored R r) ∧ A.wire R r = B.wire R r
def Matched (vocab width : ℕ) (A B : ConstraintSet) (a c : Constraint) : Prop := a = c ∧ (∀ id n on, c = .automaton id n on → 0 < n ∧ ∀ u < vocab, ∀ k < n, A.steps id u k = B.steps id u k) ∨
  ∃ P Q, a = .probe P ∧ c = .probe Q ∧ ∀ R : Run, R.d_model ≤ width → P.fires R = Q.fires R
theorem finds_congr {n vocab} {s t : Mat ℤ} (pos : 0 < n) (h : ∀ u < vocab, ∀ k < n, s u k = t u k) : ∀ l, (∀ u ∈ l, u < vocab) → ∀ k < n, automatonMatches n s k l = automatonMatches n t k l
  | [], _, _, _ => rfl
  | u :: l, a, k, c => by
    have := Int.emod_lt_of_pos (t u k) (Int.natCast_pos.2 pos)
    simp only [automatonMatches, h u (a _ (.head _)) k c, finds_congr pos h l (fun _ => (a _ <| .tail _ ·)) (t u k % n).toNat (by omega)]
theorem alike {vocab width} {A : ConstraintSet} (h : List.Forall₂ (fun a c => a.1 = c.1 ∧ Matched vocab width A B a.2 c.2) A.items B.items) (e : A.tokenizer = B.tokenizer ∧ A.flag = B.flag ∧ A.reveal = B.reveal ∧ A.start_token = B.start_token) : A.Alike vocab width B := by
  have each {α : Type} {f g : String × Constraint → α} (k : ∀ n a c, Matched vocab width A B a c → f (n, a) = g (n, c)) : A.items.map f = B.items.map g := by
    generalize A.items = l, B.items = m at h; induction h with | nil => rfl | @cons a c _ _ p _ ih => obtain ⟨_, _⟩ := a; obtain ⟨_, _⟩ := c; obtain ⟨⟨⟩, p⟩ := p; rw [List.map_cons, List.map_cons, ih, k _ _ _ p]
  have look {f g : Constraint → Bool} (k : ∀ a c, Matched vocab width A B a c → f a = g c) (n) : (A.items.lookup n).any f = (B.items.lookup n).any g := by
    have := congrArg (List.lookup n · |>.any id) (each (f := fun y => (y.1, f y.2)) (g := fun y => (y.1, g y.2)) fun _ _ _ p => congrArg _ (k _ _ p))
    simpa only [lookup_map (fun _ => f), lookup_map (fun _ => g), Option.any_map, id] using this
  have q : A.question = B.question := by
    let f : String × Constraint → Option (List ℕ) := fun | (_, .question _ l) => some l | _ => none
    have := congrArg (List.findSome? id · |>.getD []) (each (f := f) (g := f) (by rintro _ _ _ (⟨rfl, -⟩ | ⟨_, _, rfl, rfl, -⟩) <;> rfl)); simp only [List.findSome?_map] at this; exact this
  refine ⟨congrArg List.sum (each (by rintro _ _ _ (⟨rfl, -⟩ | ⟨_, _, rfl, rfl, -⟩) <;> rfl)), fun R r w t => ?_⟩
  have named : A.bitOfName R r = B.bitOfName R r := funext (look (by
    rintro c _ (⟨rfl, k⟩ | ⟨_, _, rfl, rfl, k⟩); swap; · simp only [ConstraintSet.bit, q, k R w]
    cases c <;> simp only [ConstraintSet.bit, q, e.1, e.2.2.2]
    exact finds_congr (k _ _ _ rfl).1 (k _ _ _ rfl).2 _ (fun u m => t u (by unfold Request.text; split at m <;> simp [m])) _ (k _ _ _ rfl).1))
  have kind {f : Constraint → Bool} (k : ∀ P, f (.probe P) = false) := look (f := f) (g := f) (by rintro _ _ (⟨rfl, -⟩ | ⟨_, _, rfl, rfl, -⟩) <;> simp only [k])
  have shown : A.revealed R r = B.revealed R r := by unfold ConstraintSet.revealed; simp only [named, e.2]; congr 2; funext n; rw [kind fun _ => rfl]
  refine ⟨shown, forall₂_congr fun n D => imp_congr_left ?_, by unfold ConstraintSet.wire; rw [shown]; dsimp only; congr 3; funext n; rw [kind fun _ => rfl]⟩
  let f : String × Constraint → String × Constraint | (n, .probe _) => (n, .piece) | y => y
  have k (l : List _) : (n, .scored D) ∈ l.map f ↔ (n, .scored D) ∈ l := ⟨fun m => by obtain ⟨⟨_, c⟩, m, z⟩ := List.mem_map.1 m; cases c <;> cases z; exact m, List.mem_map_of_mem (f := f)⟩
  rw [← k, ← k B.items, each (g := f) (by rintro _ _ _ (⟨rfl, -⟩ | ⟨_, _, rfl, rfl, -⟩) <;> rfl)]

/-! ## Values that hold a member's -/
def Shelf.row (K : Shelf) (Q : Probe) (i c : ℕ) : ℤ := (Q.taps.lookup (K.tap i)).elim 0 (· c)
def Shelf.Lies (K : Shelf) (width : ℕ) (X : Says.Facts) (place : String → ℕ) (text : Constraints) (x : Values) (B : ConstraintSet) (b : ℕ) : Constraint → Prop
  | .probe Q => (∀ i ≤ K.depth, ∀ c < width, x.word i b c = K.row Q i c) ∧ (X.thresholds.getD b none = none → K.figure x b = Q.threshold) ∧ (X.counts.getD b none = none → K.figure x (K.many + b) = Q.min_hits) ∧ K.figure x (2 * K.many + K.question + b) = Q.bias.getD 0
  | .question _ m => K.tokens x (2 * K.many) m.length = m | .classifier _ m => K.tokens x (3 * K.many + K.question) m.length = m
  | .automaton id .. => ∀ p ∈ K.slot place text id, ∀ u < K.vocab, ∀ k < 64, x.step u p k = B.steps id u k | _ => True
theorem tap_inj {i j} (a : i ≤ K.depth) (c : j ≤ K.depth) : K.tap i = K.tap j → i = j := by unfold Shelf.tap; split_ifs <;> simp; omega
theorem sum_taps {τ} {l : List ℕ} (nd : l.Nodup) (le : ∀ i ∈ l, i ≤ K.depth) (F : Tap → τ → ℚ) : ∀ t : List (Tap × τ), (t.map (·.1)).Nodup → (∀ y ∈ t, y.1 ∈ l.map K.tap) → (l.map fun i => (t.lookup (K.tap i)).elim 0 (F (K.tap i))).sum = (t.map fun y => F y.1 y.2).sum
  | [], _, _ => by simp
  | (a, w) :: t, u, k => by
    obtain ⟨i, m, rfl⟩ := List.mem_map.1 (k _ (.head _)); obtain ⟨new, u⟩ := List.nodup_cons.1 u
    rw [List.map_cons, List.sum_cons, ← sum_taps nd le F t u fun _ => (k _ <| .tail _ ·), ← List.sum_toFinset _ nd, ← List.sum_toFinset _ nd, ← sum_ite_eq_of_mem' l.toFinset i (fun _ => F (K.tap i) w) (List.mem_toFinset.2 m), ← sum_add_distrib]
    refine sum_congr rfl fun j n => ?_; rw [List.lookup_cons]; split_ifs with z
    · rw [z, beq_self_eq_true, List.lookup_eq_none_iff.2 fun q y => by simpa using fun e => new (List.mem_map.2 ⟨q, y, Eq.symm e⟩)]; simp
    · rw [beq_false_of_ne fun e => z (tap_inj (le _ (List.mem_toFinset.1 n)) (le _ m) e), zero_add]
theorem matched {width c n} (wide : width ≤ K.pitch) (h : sitsAs K E X ex tokens unit place text b v (K.item ⟨0, 0⟩ b v)) (a : K.Like v (K.item ⟨0, 0⟩ b v) c) (m : (n, c) ∈ B.items) (ok : B.InBounds K.vocab K.depth width)
    (z : K.Lies width X place text x B b c) : Matched K.vocab width (K.block x place text) B (K.item x b v) c := by
  replace ok := ok _ m
  obtain e | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨d, e, k⟩ := item_cases K b v <;> rw [e] at h a ⊢
  · obtain ⟨Q, rfl, ⟨p, w, c⟩, t, mh, th, bi⟩ := a; obtain ⟨-, -, rd, th', mh'⟩ := of_decide_eq_true h; obtain ⟨z, zt, zm, zb⟩ := z
    refine .inr ⟨_, _, rfl, rfl, fun R r => ?_⟩
    have a : (K.probe x b v).min_hits = Q.min_hits := by unfold Shelf.probe; dsimp only; cases s : said (v.field "min_hits"); exacts [zm (Option.or_eq_none_iff.1 (mh'.trans s)).2, (mh _ s).symm]
    have a' : (K.probe x b v).threshold = Q.threshold := by unfold Shelf.probe; dsimp only; cases s : said (v.field "threshold"); exacts [zt (th'.trans s), (th _ s).symm]
    have lev : (K.probe x b v).reading R = Q.reading R := funext fun l => by
      have rows : let s := (K.lines (v.field "at")).getD (List.range (K.depth + 1)); s.Nodup ∧ (∀ i ∈ s, i ≤ K.depth) ∧ ∀ y ∈ Q.taps, y.1 ∈ s.map K.tap := by
        cases s : K.lines (v.field "at"); swap; · exact ⟨(rd.2 _ s).1, (rd.2 _ s).2, fun y o => t _ s ▸ List.mem_map_of_mem o⟩
        refine ⟨List.nodup_range, fun i o => Nat.le_of_lt_succ (List.mem_range.1 o), fun ⟨y, _⟩ o => List.mem_map.2 ?_⟩
        cases y; exacts [have := (ok.2.1 _ o).1 _ rfl; ⟨_, List.mem_range.2 (by omega), if_pos this⟩, ⟨_, List.mem_range.2 K.depth.lt_succ_self, if_neg (lt_irrefl _)⟩]
      unfold Probe.reading; rw [← sum_taps rows.1 rows.2.1 (fun s (w : Vec ℤ) => dotQ R.d_model (R.atTap l s) (w ·)) _ ok.1 rows.2.2]
      refine congrArg₂ _ (congrArg (_ * List.sum ·) (List.map_map.trans (List.map_congr_left fun i o => ?_))) (by unfold Shelf.probe; dsimp only; split; exacts [congrArg _ zb, by rw [bi ‹_›]])
      refine (sum_congr rfl fun c o' => ?_ : _ = ∑ c ∈ range R.d_model, R.atTap l (K.tap i) c * K.row Q i c).trans (by unfold Shelf.row; cases List.lookup (K.tap i) _ <;> simp [dotQ])
      have := mem_range.1 o'; rw [← z i (rows.2.1 i o) c (by omega)]; simp [show c < K.pitch by omega, Shelf.tap]
    funext s q; simp only [Probe.fires, lev, a, a', p, w, c]; rfl
  iterate 2 · obtain ⟨l, rfl, u⟩ := a; simp only [Shelf.tokens, List.length_map, List.length_range] at u; exact .inl ⟨congrArg _ (u ▸ z), nofun⟩
  obtain rfl : c = d := by cases d <;> first | exact a | simp [Constraint.name] at k
  refine .inl ⟨rfl, ?_⟩; rintro id _ _ rfl; obtain ⟨-, rfl, u⟩ := of_decide_eq_true h; obtain ⟨p, sl, -⟩ := (Option.any_eq_true ..).1 u
  exact ⟨by omega, fun u a k c => by simp only [Shelf.block, a, c, sl, and_self, if_true, Option.elim, z p sl u a k c]⟩
theorem paired (h : B.Instantiates text) : List.Forall₂ (fun y z => z.1 = y.1 ∧ Admits default y.2 z.2.written) text.items B.items := by
  replace h := h.1; generalize text.items = l, B.items = m at h
  induction l generalizing m with
  | nil => rw [FieldsAdmit, List.map_eq_nil_iff] at h; exact h ▸ .nil
  | cons a l ih => rw [FieldsAdmit] at h; obtain ⟨_, _, e, p, q⟩ := h; obtain ⟨y, z, rfl, u, rfl⟩ := List.map_eq_cons_iff.1 e; exact .cons ⟨(Prod.mk.inj u).1, (Prod.mk.inj u).2 ▸ p⟩ (ih _ q)
theorem started (h : sitsIn K E X ex tokens unit place text) (a : B.Instantiates text) : B.start_token = E.start := by
  have := a.2.2.2.2.symm.trans (of_decide_eq_true h).2.2.2.2; revert this; cases B.start_token <;> cases E.start <;> simp
theorem block_alike {width} (wide : width ≤ K.pitch) (h : sitsIn K E X ex tokens unit place text) (a : B.Instantiates text) (ok : B.InBounds K.vocab K.depth width)
    (z : ∀ y ∈ B.items, K.Lies width X place text x B (place y.1) y.2) : (K.block x place text).Alike K.vocab width B := by
  refine alike (List.forall₂_map_left_iff.2 (List.forall₂_iff_zip.2 ⟨(paired a).length_eq, fun {y c} m => ?_⟩)) ⟨by simp only [Shelf.block, a.2.1]; cases B.tokenizer <;> rfl, a.2.2.1, a.2.2.2.1, (start_eq h).trans (started h a).symm⟩
  obtain ⟨e, k⟩ := List.forall₂_zip (paired a) m; obtain ⟨p, q⟩ := List.of_mem_zip m; obtain ⟨u, w⟩ := of_decide_eq_true ((of_decide_eq_true h).1 y p)
  exact ⟨e.symm, matched wide w (like u k) q ok (e ▸ z c q)⟩

/-- The private values of all blocks, by their places. -/
structure Stock where
  (probe : ℕ → Option Probe) (question prompt : Option (List ℕ)) (table : ℕ → Option (Mat ℤ))
namespace Stock
variable (S : Stock) (K X) (Z : Sizes) (shown : List ℕ) (width : ℕ)
def number (n : ℕ) : Option ℤ := if n < K.many then if X.thresholds.getD n none = none then (S.probe n).map (·.threshold) else none
  else if n < 2 * K.many then if X.counts.getD (n - K.many) none = none then (S.probe (n - K.many)).map (·.min_hits) else none else if n < 2 * K.many + K.question then S.question.map (·.getD (n - 2 * K.many) 0)
  else if n < 3 * K.many + K.question then (S.probe (n - (2 * K.many + K.question))).map (·.bias.getD 0) else S.prompt.map (·.getD (n - (3 * K.many + K.question)) 0)
def values (y : Values) : Values :=
  ⟨fun i j c => if i ≤ K.depth then (S.probe j).elim (y.word i j c) fun Q => if c < width then K.row Q i c else 0
      else if j = 0 then (S.number K X (c / 5)).elim (y.word i j c) fun z => (z + 32896 * 0x10001000100010001) / 2 ^ (16 * (c % 5)) % 65536 - 32896 else y.word i j c,
    fun v p k => (S.table p).elim (y.step v p k) fun t => if v < K.vocab then t v k else 0⟩
structure Fit : Prop where
  sizes : (Z.lines = K.depth + 1 ∧ Z.many = K.many ∧ Z.pitch = K.pitch ∧ Z.question = K.question ∧ Z.vocabulary = K.vocab) ∧ (Z.anchored ∧ X.first = none) ∧ K.vocab ≤ 2 ^ 20 ∧ K.vocab ≤ Z.tokens ∧ width ≤ K.pitch ∧ Z.Roomy
  probe : ∀ j, ∀ Q ∈ S.probe j, j < K.many ∧ (∀ y ∈ Q.taps, ∀ c < width, InBytes 2 (y.2 c)) ∧ (InBytes 10 Q.min_hits ∧ InBytes 10 Q.threshold ∧ ∀ b ∈ Q.bias, InBytes 10 b) ∧ ∀ l ∈ X.reads.getD j none, Q.taps.map (·.1) = l.map K.tap ∧ ∀ i ∈ l, i ≤ K.depth
  question : ∀ m ∈ S.question, m.length = K.question ∧ ∀ u ∈ m, u < K.vocab
  prompt : ∀ m ∈ S.prompt, m.length = Z.prompt ∧ (∀ u ∈ m, u < K.vocab) ∧ ∀ s ∈ Z.start, m.head? = some s
  table : ∀ p, ∀ t ∈ S.table p, p < Z.patterns ∧ p ∉ shown ∧ ∀ u < K.vocab, ∀ k < 64, InBytes 1 (t u k)
def Has (place : String → ℕ) (text : Constraints) (B : ConstraintSet) (b : ℕ) : Constraint → Prop
  | .probe Q => Q ∈ S.probe b | .question _ m => m ∈ S.question | .classifier _ m => m ∈ S.prompt | .automaton id .. => ∀ p ∈ K.slot place text id, B.steps id ∈ S.table p | _ => True
variable {S K X Z shown width} (fit : S.Fit K X Z shown width) {y : Values}
include fit
theorem figure (n) : Z.figure (S.values K X width y) n = (S.number K X n).getD (Z.figure y n) := by
  have small : ∀ z ∈ S.number K X n, InBytes 10 z := by
    have := fit.sizes.2.2.1
    have k {m : List ℕ} (h : ∀ u ∈ m, u < K.vocab) (i) : InBytes 10 (m.getD i 0 : ℕ) := by
      have : m.getD i 0 ≤ K.vocab := (lt_or_ge i m.length).elim (fun c => List.getD_eq_getElem _ _ c ▸ (h _ (List.getElem_mem c)).le) fun c => List.getD_eq_default _ _ c ▸ Nat.zero_le _
      simp only [InBytes]; omega
    unfold number; split_ifs <;> intro z o <;> first | obtain ⟨Q, m, rfl⟩ := Option.map_eq_some_iff.1 o | cases o
    exacts [(fit.probe _ _ m).2.2.1.2.1, (fit.probe _ _ m).2.2.1.1, k (fit.question _ m).2 _, by cases e : Q.bias; exacts [by simp [InBytes], (fit.probe _ _ m).2.2.1.2.2 _ e], k (fit.prompt _ m).2.1 _]
  rw [Sizes.figure, sum_congr rfl fun i m => by have := mem_range.1 m; simp only [values, fit.sizes.1.1, Nat.not_succ_le_self, if_false, if_true, show (5 * n + i) / 5 = n by omega, show (5 * n + i) % 5 = i by omega]; rfl]
  cases e : S.number K X n; · simp only [Sizes.figure, fit.sizes.1.1]; rfl
  have := small _ e; simp [InBytes, sum_range_succ] at this ⊢; omega
theorem lawful {steps} (h : Z.Lawful X shown steps y) : Z.Lawful X shown steps (S.values K X width y) := by
  obtain ⟨⟨e1, e2, e3, e4, e5⟩, ⟨an, none⟩, -⟩ := fit.sizes
  have got {m : List ℕ} (h : ∀ u ∈ m, u < K.vocab) {i} (c : i < m.length) : (0 : ℤ) ≤ (m.getD i 0 : ℕ) ∧ ((m.getD i 0 : ℕ) : ℤ) < Z.vocabulary := by have := h _ (List.getElem_mem c); rw [List.getD_eq_getElem _ _ c]; omega
  refine ⟨⟨fun i hi j hj c hc => ?_, fun v hv q hq k hk => ?_, fun n hn => ?_⟩, fun j hj => ⟨fun l m i hi no c hc => ?_, fun t m => ?_, fun t m => ?_⟩, by simp [none], fun q m v hv k hk => ?_⟩
  · have := h.1.1 i hi j hj c hc; simp only [values]; split; swap; · split; exacts [by cases S.number .. <;> simp only [Option.elim] <;> omega, this]
    cases e : S.probe j; · exact this
    simp only [Option.elim, Shelf.row]; split; swap; · omega
    split; swap; · omega
    rename_i u; obtain ⟨_, _, u, -⟩ := List.lookup_eq_some_iff.1 u; simpa [InBytes] using (fit.probe _ _ e).2.1 _ (u ▸ List.mem_append_right _ (.head _)) c ‹_›
  · simp only [values]; cases e : S.table q; · exact h.1.2.1 v hv q hq k hk
    simp only [Option.elim, Sizes.sunk, an, if_true]; split; exacts [by simpa [InBytes] using (fit.table _ _ e).2.2 v ‹_› k hk, by omega]
  · have := h.1.2.2 n hn; rw [figure fit]; revert this; unfold number Sizes.kind; unfold Sizes.numbers at hn; rw [e2, e4] at hn ⊢
    by_cases a : n < 2 * K.many; · simp [a]
    rw [if_neg a, if_neg a, if_neg (show ¬n < K.many by omega)]; split; · cases e : S.question; exacts [id, fun _ => ⟨fun _ => got (fit.question _ e).2 (by have := (fit.question _ e).1; omega), nofun⟩]
    split; · simp
    cases e : S.prompt; · exact id
    obtain ⟨a, b, c⟩ := fit.prompt _ e
    refine fun _ => ⟨fun _ => got b (by omega), fun k s m => ?_⟩
    obtain rfl : n = 3 * K.many + K.question := by split_ifs at k <;> omega
    simp [← List.head?_eq_getElem?, c s m]
  · have := (h.2.1 j hj).1 l m i hi no c hc; simp only [values, if_pos (show i ≤ K.depth by omega)]; cases e : S.probe j; · exact this
    obtain ⟨a, b⟩ := (fit.probe _ _ e).2.2.2 l m
    simp only [Option.elim, Shelf.row]; rw [List.lookup_eq_none_iff.2 fun q u => ?_, ite_self]
    obtain ⟨k, w, z⟩ := List.mem_map.1 (a ▸ List.mem_map_of_mem u); simpa using fun s : K.tap i = q.1 => no (tap_inj (b k w) (by omega) (z.trans s.symm) ▸ w)
  · rw [figure fit, number, if_pos (e2 ▸ hj), if_neg (by rw [m]; nofun)]; exact (h.2.1 j hj).2.1 t m
  · rw [figure fit, number, if_neg (by omega), if_pos (by omega), show Z.many + j - K.many = j by omega, if_neg (by rw [m]; nofun)]; exact (h.2.1 j hj).2.2 t m
  · simp only [values]; cases e : S.table q; exacts [h.2.2.2 q m v hv k hk, absurd m (fit.table _ _ e).2.1]
theorem lies {c} (a : Z.Agree (S.values K X width y) x) (h : S.Has K place text B b c) : K.Lies width X place text x B b c := by
  obtain ⟨⟨e1, e2, e3, e4, e5⟩, -, -, few, wide, ⟨many, five, -⟩, -⟩ := fit.sizes; rw [Sizes.numbers, e2, e4] at five
  have fig n (hn : n < 3 * K.many + K.question + Z.prompt) : K.figure x n = (S.number K X n).getD (Z.figure y n) :=
    (sum_congr rfl fun i m => by have := mem_range.1 m; rw [a.1 _ le_rfl _ many _ (by omega), e1]).trans (figure fit n)
  have list {m : List ℕ} {f} (k : ∀ i < m.length, K.figure x (f + i) = (m.getD i 0 : ℕ)) : K.tokens x f m.length = m :=
    List.ext_getElem (by simp [Shelf.tokens]) fun i _ c => by simp [Shelf.tokens, k i c, c]
  cases c <;> try trivial
  · have := (fit.probe _ _ h).1; replace h : S.probe b = some _ := h
    refine ⟨fun i hi c hc => ?_, fun z => ?_, fun z => ?_, ?_⟩
    · rw [← a.1 i (by omega) b (by omega) c (by omega)]; simp only [values, hi, h, hc, if_true, Option.elim]
    · rw [fig _ (by omega), number, if_pos this, if_pos z, h]; rfl
    · rw [fig _ (by omega), number, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, if_pos z, h]; rfl
    · rw [fig _ (by omega), number, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, h]; rfl
  · have := (fit.question _ h).1; exact list fun i c => by rw [fig _ (by omega), number, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, show S.question = some _ from h]; rfl
  · have := (fit.prompt _ h).1; exact list fun i c => by rw [fig _ (by omega), number, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left, show S.prompt = some _ from h]; rfl
  · intro p m u hu k hk; have := h p m; rw [← a.2 u (by omega) p (fit.table _ _ this).1 k hk]; simp only [values, this.out, hu, if_true, Option.elim]
end Stock
theorem cell_eq {n a c} (h : K.Like v a c) : K.cell place text n c = K.cell place text n a := by
  cases a <;> first | exact congrArg _ h | (obtain ⟨_, rfl, -⟩ := h; rfl)
theorem pick {α} (p : α → Prop) (h : ∀ a b, p a → p b → a = b) : ∃ o : Option α, ∀ a, a ∈ o ↔ p a := by
  by_cases k : ∃ a, p a; exacts [let ⟨a, u⟩ := k; ⟨a, fun b => ⟨by rintro ⟨⟩; exact u, fun w => h _ _ u w ▸ rfl⟩⟩, ⟨none, fun a => ⟨nofun, fun w => absurd ⟨a, w⟩ k⟩⟩]
/-- **Members have lawful values**, if any values are lawful, and the blocks in them tell the same. -/
theorem laid {spec : Spec} {raw shown steps y blocks} (h : sits E X ex tokens spec) (far : apart spec shown) (few : E.vocabulary ≤ 2 ^ 20) : let Z := Blocks.sizesOf E E.channels raw; Z.Roomy → Z.Lawful X shown steps y →
    List.Forall₂ (fun B text => B.Instantiates text ∧ B.InBounds spec.vocab spec.depth spec.width) blocks spec.blocks →
    ∃ x, Z.Lawful X shown steps x ∧ ∀ x', Z.Agree x x' → List.Forall₂ (ConstraintSet.Alike spec.vocab spec.width) (spec.blocks.map (spec.shelf.block x' (spec.guards.place spec.vocab))) blocks := by
  intro Z room law all
  obtain ⟨⟨shelf, pos, spare, wide, start, big, an⟩, -, each, -⟩ := of_decide_eq_true h; replace far := of_decide_eq_true far
  change List.Forall₂ (fun B text => _ ∧ ConstraintSet.InBounds B spec.shelf.vocab spec.shelf.depth _) _ _ at all; change ∃ x, _ ∧ ∀ x', _ → List.Forall₂ (ConstraintSet.Alike spec.shelf.vocab _) _ _
  generalize spec.shelf = K, spec.guards.place _ = place, spec.width = width, spec.blocks = texts, (if spec.families.any (·.scheme = .bf16) then 32 else 0) = unit at *
  let In (text : Constraints) (B : ConstraintSet) (y : String × Constraint) := (B, text) ∈ blocks.zip texts ∧ y ∈ B.items
  have good {text B z} (m : In text B z) : ∃ v, (z.1, v) ∈ text.items ∧ K.Like v (K.item ⟨0, 0⟩ (place z.1) v) z.2 ∧ sitsAs K E X ex tokens unit place text (place z.1) v (K.item ⟨0, 0⟩ (place z.1) v) := by
    have p := paired (List.forall₂_zip all m.1).1; obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m.2; obtain ⟨e, k⟩ := p.get (p.length_eq ▸ lt) lt
    obtain ⟨u, w⟩ := of_decide_eq_true ((of_decide_eq_true (each _ (List.of_mem_zip m.1).2)).1 _ (List.get_mem _ ⟨i, p.length_eq ▸ lt⟩))
    rw [show B.items[i].1 = _ from e]; exact ⟨_, List.get_mem .., like u k, w⟩
  have one {t : Constraints} {B : ConstraintSet} {z t' B' z' key tag tag'} (m : In t B z) (m' : In t' B' z') (c : K.cell place t z.1 z.2 = some (key, tag)) (c' : K.cell place t' z'.1 z'.2 = some (key, tag')) : (B = B' ∧ tag = tag' ∧ (z.1 = z'.1 → z = z')) ∧ (key.1 = 3 → key.2 ∉ shown) := by
    have at' {t B z q} (m : In t B z) (c : K.cell place t z.1 z.2 = some q) : ∃ i, blocks[i]? = some B ∧ (q, i) ∈ texts.zipIdx.flatMap fun (text, i) => text.items.filterMap fun y => (K.cell place text y.1 (K.item ⟨0, 0⟩ (place y.1) y.2)).map (·, i) := by
      obtain ⟨i, e⟩ := List.getElem?_of_mem m.1; obtain ⟨a, b⟩ := List.getElem?_zip_eq_some.1 e; obtain ⟨v, u, l, -⟩ := good m
      exact ⟨i, a, List.mem_flatMap.2 ⟨(t, i), List.mem_zipIdx_iff_getElem?.2 b, List.mem_filterMap.2 ⟨_, u, by rw [← cell_eq l, c]; rfl⟩⟩⟩
    obtain ⟨i, a, u⟩ := at' m c; obtain ⟨j, b, w⟩ := at' m' c'; cases (far _ u).2 _ w rfl; cases a.symm.trans b
    refine ⟨⟨rfl, rfl, List.inj_on_of_nodup_map ?_ m.2 m'.2⟩, (far _ u).1⟩
    have p := paired (List.forall₂_zip all m.1).1; have := (of_decide_eq_true (each _ (List.of_mem_zip m.1).2)).2.1.1
    rwa [show B.items.map (·.1) = t.items.map (·.1) by rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]; exact (p.imp fun _ _ k => k.1).flip]
  have same {t B n c t' B' n' c' key} (m : In t B (n, c)) (m' : In t' B' (n', c')) (a : K.cell place t n c = some (key, .inl n)) (b : K.cell place t' n' c' = some (key, .inl n')) : c = c' := let k := (one m m' a b).1.2; congrArg (·.2) (k.2 (Sum.inl.inj k.1))
  choose probe hp using fun j => pick (fun Q => ∃ t B n, In t B (n, .probe Q) ∧ place n = j) fun _ _ ⟨_, _, _, m, e⟩ ⟨_, _, _, m', e'⟩ => Constraint.probe.inj (same (key := (0, j)) m m' (e ▸ rfl) (e' ▸ rfl))
  obtain ⟨question, hq⟩ := pick (fun l => ∃ t B n e, In t B (n, .question e l)) fun _ _ ⟨_, _, _, _, m⟩ ⟨_, _, _, _, m'⟩ => (Constraint.question.inj (same m m' rfl rfl)).2
  obtain ⟨prompt, hc⟩ := pick (fun l => ∃ t B n e, In t B (n, .classifier e l)) fun _ _ ⟨_, _, _, _, m⟩ ⟨_, _, _, _, m'⟩ => (Constraint.classifier.inj (same m m' rfl rfl)).2
  have slot {t n id s o p} (e : K.slot place t id = some p) : K.cell place t n (.automaton id s o) = some ((3, p), .inr id) := by rw [Shelf.cell, e]; rfl
  choose table ht using fun p => pick (fun a => ∃ t B n id s o, In t B (n, .automaton id s o) ∧ K.slot place t id = some p ∧ a = B.steps id) fun _ _ ⟨_, _, _, _, _, _, m, e, a⟩ ⟨_, _, _, _, _, _, m', e', a'⟩ => by
    obtain ⟨⟨rfl, ⟨⟩, -⟩, -⟩ := one m m' (slot e) (slot e'); rw [a, a']
  have ok {t B z} (m : In t B z) := (List.forall₂_zip all m.1).2 z m.2
  have fit : Stock.Fit K X ⟨probe, question, prompt, table⟩ Z shown width := by
    refine ⟨by subst shelf; exact ⟨⟨by change _ + _ = _ - 1 + 1; omega, rfl, rfl, rfl, rfl⟩, an, few, big, wide, room⟩, fun j Q o => ?_, fun l o => ?_, fun l o => ?_, fun p a o => ?_⟩
    on_goal 1 => obtain ⟨_, _, _, m, rfl⟩ := (hp ..).1 o
    on_goal 2 => obtain ⟨_, _, _, _, m⟩ := (hq _).1 o
    on_goal 3 => obtain ⟨_, _, _, _, m⟩ := (hc _).1 o
    on_goal 4 => obtain ⟨_, _, _, _, _, _, m, s, rfl⟩ := (ht ..).1 o
    all_goals obtain ⟨v, -, l, u⟩ := good m; have k := ok m; generalize K.item .. = d at l u; cases d <;> simp only [Shelf.Like, reduceCtorEq, false_and, exists_false] at l; replace u := of_decide_eq_true u
    · obtain ⟨_, ⟨⟩, -, t, -⟩ := l; exact ⟨shelf ▸ u.1.1, fun y o => (k.2.1 y o).2, k.2.2, fun l o => have := u.2.2.1.1 ▸ o; ⟨t l this, (u.2.2.1.2 l this).2⟩⟩
    · obtain ⟨_, ⟨⟩, t⟩ := l; exact ⟨shelf ▸ t.trans u.2.2, k.1⟩
    · obtain ⟨_, ⟨⟩, t⟩ := l; exact ⟨t.trans (congrArg (·.getD 0) u.2.2.1).symm, k.1, fun s o => k.2.1 s ((started (each _ (List.of_mem_zip m.1).2) (List.forall₂_zip all m.1).1).trans o)⟩
    · cases l; obtain ⟨-, rfl, u⟩ := u; rw [s] at u; exact ⟨(of_decide_eq_true u).1, (one m m (slot s) (slot s)).2 rfl, k⟩
  refine ⟨_, Stock.lawful fit law, fun x a => List.forall₂_map_left_iff.2 (List.Forall₂.flip (List.forall₂_iff_zip.2 ⟨all.length_eq, fun {B t} m => ?_⟩))⟩
  refine block_alike fit.sizes.2.2.2.2.1 (each _ (List.of_mem_zip m).2) (List.forall₂_zip all m).1 (List.forall₂_zip all m).2 fun ⟨n, c⟩ o => Stock.lies fit a ?_
  cases c <;> try trivial
  exacts [(hp ..).2 ⟨_, _, _, ⟨m, o⟩, rfl⟩, (hq _).2 ⟨_, _, _, _, m, o⟩, (hc _).2 ⟨_, _, _, _, m, o⟩, fun p s => (ht ..).2 ⟨_, _, _, _, _, _, ⟨m, o⟩, s, rfl⟩]
end KL.Eval
