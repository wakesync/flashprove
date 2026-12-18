-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SwiftKit.lean: cheap tests on terms, hashes, and what steps and rules read. -/
import KL.Fast
set_option linter.unusedSectionVars false
namespace KL
open scoped NNRat

@[inline] def Head.old (P : ℕ → Bool) : Head → Bool | .leaf i | .power i => P i | _ => true
@[specialize] def olds (P : ℕ → Bool) (fs : List Factor) : Bool := fs.all (·.1.old P)
@[specialize] def allOld (P : ℕ → Bool) (ts : List Term) : Bool := ts.all (olds P ·.fs)
theorem Head.old_iff {P} {h : Head} : h.old P ↔ ∀ i ∈ h.ids, P i := by cases h <;> simp [old, ids]
theorem allOld_iff {P ts} : allOld P ts ↔ ∀ i ∈ ids ts, P i := by
  simp only [allOld, olds, List.all_eq_true, Head.old_iff, mem_ids]
  exact ⟨fun h i ⟨t, a, f, b, c⟩ => h t a f b i c, fun h t a f b i c => h i ⟨t, a, f, b, c⟩⟩
def Rw.old (P : ℕ → Bool) : Rw → Bool | .copy _ _ fs | .order _ fs | .back ⟨_, _, fs⟩ _ => olds P fs | _ => true
/-- The leaves that a step brings in. -/
def Step.old (P : ℕ → Bool) : Step → Bool
  | .scale u | .pad _ u => olds P u.fs | .round sent => sent.all (olds P ·.2.fs) | .use h _ _ a => olds P a.fs && allOld P h.terms
  | .rw _ r => r.old P | .both a b => a.old P && b.old P | _ => true
variable {P : ℕ → Bool}
@[simp] theorem olds_sub {s fs} : olds P (subAll s fs) = olds P fs := by simp [olds, subAll, Function.comp_def]
@[simp] theorem olds_cons {f fs} : olds P (f :: fs) = (f.1.old P && olds P fs) := rfl
@[simp] theorem olds_nil : olds P [] = true := rfl
@[simp] theorem olds_append {fs gs} : olds P (fs ++ gs) = (olds P fs && olds P gs) := List.all_append
theorem Rw.old_ok {t : Term} {r : Rw} {ts} (h : r.apply t = some ts) (a : r.old P) (b : olds P t.fs) : allOld P ts := by
  obtain ⟨c, bs, fs⟩ := t
  cases r <;> simp only [apply, Option.bind_eq_some_iff] at h <;> (try obtain ⟨v, -, h⟩ := h) <;> (repeat' split at h) <;> cases h <;>
    simp_all [allOld, Term.put, old, Head.old, coin]
theorem allOld_pull {j ts q} (h : pull j ts = some q) : allOld P ts = (olds P q.1.fs && allOld P q.2) := (pull_perm h).all_eq
theorem Step.old_ok {now beside live} {x : Step} {c c' : Claim} (h : x.apply now beside live c = some c') (a : x.old P) (b : allOld P c.terms) : allOld P c'.terms := by
  induction x generalizing c c' <;> simp only [apply, Option.ite_none_right_eq_some, Option.some.injEq, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  case both x y ih ih' => obtain ⟨-, _, e, e'⟩ := h; simp only [old, Bool.and_eq_true] at a; exact ih' e' a.2 (ih e a.1 b)
  case rw => obtain ⟨q, e, ts, e', rfl⟩ := h; rw [allOld_pull e, Bool.and_eq_true] at b; simpa [allOld] using And.intro (Rw.old_ok e' a b.1) b.2
  case collect => obtain ⟨q, e, q', e', -, rfl⟩ := h; rw [allOld_pull e, allOld_pull e'] at b; dsimp only; split <;> simp_all [allOld]
  case round =>
    split at h; · cases h
    obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
    simp_all [allOld, old, roundTerms, Term.times, coin, Head.old]; exact a
  all_goals obtain ⟨-, rfl⟩ := h
  case start k how =>
    simp only [allOld, List.all_eq_true] at b ⊢
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    rw [List.getElem_zipWith]
    have := b _ (List.getElem_mem (l := c.terms) (n := i) (by simp at hi; omega))
    unfold Term.start; split
    · simpa [Term.times, coin, Head.old] using this
    · simp only [olds, List.all_cons, List.all_flatMap, List.all_eq_true, Bool.and_eq_true] at this ⊢
      refine ⟨rfl, fun f hf g hg => ?_⟩
      unfold raise at hg; split at hg <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      exacts [by rcases hg with rfl | rfl <;> rfl, hg ▸ this f hf]
  case point v ks =>
    have : olds P (ks.mapIdx fun b k => ((.bit k b, [var v]) : Factor)) := List.all_eq_true.2 fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_mapIdx.1 hf; rfl
    simp_all [allOld, Term.inside]
  case times o => cases o <;> simp_all [allOld, Term.times, coin, Head.old]
  all_goals simp_all [allOld, old, Term.inside, Term.times, Term.inst, coin, Head.old]

@[inline] def Head.read (now : ℕ) (P : ℕ → Bool) : Head → Bool | .leaf i | .power i => P i | .vec k | .pow k _ | .bit k _ => k.1 < now → P k.2 | _ => true
@[specialize] def allRead (now : ℕ) (P : ℕ → Bool) (c : Claim) : Bool := c.terms.all (·.fs.all (·.1.read now fun i => i % 8 ∉ [5, 6] → P (i / 8)))
theorem allRead_iff {now c} : allRead now P c ↔ ∀ i ∈ c.reads now, P i := by
  have (P) (h : Head) : h.read now P ↔ (∀ i ∈ h.ids, P i) ∧ ∀ k ∈ h.names, k.1 < now → P k.2 := by cases h <;> simp [Head.read, Head.ids, Head.names, -Prod.forall, -decide_implies]
  simp only [allRead, List.all_eq_true, this, Claim.reads, under, List.forall_mem_map, List.forall_mem_append, List.forall_mem_filter, mem_ids, mem_names, decide_eq_true_eq]
  exact ⟨fun h => ⟨fun i ⟨t, a, f, b, c⟩ => (h t a f b).1 i c, fun i ⟨t, a, f, b, c⟩ => (h t a f b).2 i c⟩, fun h t a f b => ⟨fun i c => h.1 i ⟨t, a, f, b, c⟩, fun i c => h.2 i ⟨t, a, f, b, c⟩⟩⟩
@[specialize] def Props.every (Q : Props) (P : ℕ → Bool) : Bool := Q.claims.all (allOld P ·.terms) && Q.debts.all fun
  | .late q o => q.all P && allRead o.now P o.c && o.given.all (P ·.1) | .third _ o | .over o => allRead o.now P o.c && o.given.all (P ·.1) | d => d.ids.all P
theorem Props.every_eq (Q : Props) : Q.every P = Q.ids.all P := by
  rw [Bool.eq_iff_iff]; simp only [every, ids, Bool.and_eq_true, List.all_eq_true, allOld_iff, List.forall_mem_append, List.forall_mem_flatMap]
  refine and_congr_right' (forall₂_congr fun d _ => ?_)
  split; rotate_right; · exact List.all_eq_true
  all_goals simp only [Bool.and_eq_true, allRead_iff, Debt.ids, Over.ids, List.forall_mem_append, List.forall_mem_map, List.all_eq_true, and_assoc, Option.all_eq_true, Option.mem_toList]
/-- The terms with a coin of this round. -/
def Claim.hot (now : ℕ) (c : Claim) : Claim := ⟨[], c.terms.filter (·.fs.any fun f => match f.1 with | .vec k | .pow k _ | .bit k _ => k.1 = now | _ => false)⟩
theorem hot_same (now) (room : Factor → Name → Prop) (c : Claim) : (names (c.hot now).terms).filter (·.1 = now) = (names c.terms).filter (·.1 = now) ∧ (c.hot now).deg now = c.deg now ∧
    ((∀ t ∈ (c.hot now).terms, ∀ f ∈ t.fs, ∀ k ∈ f.1.names, k.1 = now → room f k) ↔ ∀ t ∈ c.terms, ∀ f ∈ t.fs, ∀ k ∈ f.1.names, k.1 = now → room f k) := by
  obtain ⟨u, ts⟩ := c
  simp only [Claim.hot, names, Claim.deg]
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.filter_cons]; split; · simp only [List.flatMap_cons, List.filter_append, List.map_cons, List.foldr_cons, List.forall_mem_cons, ih, and_self]
    have no (f) (m : f ∈ t.fs) : (∀ k ∈ f.1.names, k.1 ≠ now) ∧ f.1.deg now = 0 := by
      have := mt (fun x => List.any_eq_true.2 ⟨f, m, x⟩) ‹_›; clear * - this; obtain ⟨h, _⟩ := f; cases h <;> simp_all [Head.names, Head.deg]
    rw [List.flatMap_cons, List.filter_append, (List.filter_eq_nil_iff (l := t.fs.flatMap _)).2 (List.forall_mem_flatMap.2 fun f m k a => by simpa using (no f m).1 k a), List.map_cons, List.foldr_cons, List.forall_mem_cons,
      show t.deg now = 0 from List.sum_eq_zero (List.forall_mem_map.2 fun f m => (no f m).2), and_iff_right fun f m k a b => absurd b ((no f m).1 k a)]
    simpa only [List.nil_append, Nat.zero_max] using ih
theorem watch_hot (p made q now) (c : Claim) : (Luck.late q now (c.hot now)).watch p made = (Luck.late q now c).watch p made := by
  simp only [Luck.watch, Luck.new, Luck.err, Luck.fits, hot_same now (fun f k => (if f.1 = .vec k then (f.2.getD 0 (num 0)).most else 0) < lateRoom made k.2) c]
theorem watch_third (p made q now) (c : Claim) : (Luck.third q now (c.hot now)).watch p made = (Luck.third q now c).watch p made := by
  simp only [Luck.watch, Luck.new, Luck.err, Luck.fits, hot_same now (fun f k => (if f.1 = .vec k then (f.2.getD 0 (num 0)).most else 0) < thirdRoom made q k.2) c]

/-! ## What a draw reads -/

def Head.before (n : ℕ) : Head → Bool | .vec k | .pow k _ | .bit k _ => k.1 < n | _ => true
/-- All coins are of rounds before n. -/
def cold (n : ℕ) (ts : List Term) : Bool := ts.all (·.fs.all (·.1.before n))
theorem cold_iff {n ts} : cold n ts ↔ ∀ k ∈ names ts, k.1 < n := by
  have (h : Head) : h.before n ↔ ∀ k ∈ h.names, k.1 < n := by cases h <;> simp [Head.before, Head.names]
  simp only [cold, List.all_eq_true, this, mem_names]
  exact ⟨fun h i ⟨t, a, f, b, c⟩ => h t a f b i c, fun h t a f b i c => h i ⟨t, a, f, b, c⟩⟩
def sumDeg (now : ℕ) : List Factor → ℕ → ℕ | [], s => s | f :: fs, s => sumDeg now fs (s + f.1.deg now)
def maxDeg (now : ℕ) : List Term → ℕ → ℕ | [], m => m | t :: ts, m => maxDeg now ts (max m (sumDeg now t.fs 0))
theorem maxDeg_eq (now) (c : Claim) : maxDeg now c.terms 0 = c.deg now := by
  have a (fs s) : sumDeg now fs s = s + (fs.map (·.1.deg now)).sum := by induction fs generalizing s <;> simp [sumDeg, *, add_assoc]
  have b (ts m) : maxDeg now ts m = max m ((ts.map (Term.deg now)).foldr max 0) := by induction ts generalizing m <;> simp [maxDeg, *, Term.deg]
  simp [b, Claim.deg]
def within (now : ℕ) (counts : List ℕ) : Factor → Bool
  | (.vec k, as) => k.1 = now → (as.getD 0 (num 0)).most < counts.getD k.2 0
  | (.pow k _, _) | (.bit k _, _) => k.1 = now → 0 < counts.getD k.2 0
  | _ => true
def covers (now : ℕ) (counts : List ℕ) (c : Claim) : Bool := c.terms.all (·.fs.all (within now counts))
theorem covers_ok {now counts c} (h : covers now counts c) : c.covered now counts := fun t a ⟨f, as⟩ b k hk e => by
  have := List.all_eq_true.1 (List.all_eq_true.1 h t a) _ b
  cases f <;> simp_all [within, Head.names]
theorem cold_ok {now counts} {c : Claim} (h : cold now c.terms) : c.covered now counts ∧ c.deg now = 0 := by
  refine ⟨fun t a f b k hk e => absurd (cold_iff.1 h k (mem_names.2 ⟨t, a, f, b, hk⟩)) (by omega), ?_⟩
  have (l : List ℕ) (h : ∀ x ∈ l, x = 0) : l.foldr max 0 = 0 := by induction l <;> simp_all
  refine this _ (List.forall_mem_map.2 fun t a => List.sum_eq_zero (List.forall_mem_map.2 fun ⟨f, as⟩ b => ?_))
  have := List.all_eq_true.1 (List.all_eq_true.1 h t a) _ b
  cases f <;> simp_all [Head.before, Head.deg] <;> omega

def lacks (k : Name) : List Factor → Bool
  | [] => true
  | (.vec j, _) :: fs | (.pow j _, _) :: fs | (.bit j _, _) :: fs => (j.2 != k.2 || j.1 != k.1) && lacks k fs
  | _ :: fs => lacks k fs
def mergeFast (now : ℕ) (k : Name) (p q : Claim) : Option Claim :=
  if q.pending = p.pending ∧ (now ≤ k.1 ∧ k ∉ p.pending ∧ p.terms.all (lacks k ·.fs)) ∧ ∀ t ∈ q.terms, ∃ f ∈ t.fs, f.1 = .vec k ∨ f.1 = .pow k 1 then some ⟨p.pending, p.terms ++ q.terms⟩ else none
@[csimp] theorem merge_fast : @merge = @mergeFast := by
  funext now k p q
  have one (fs : List Factor) : lacks k fs ↔ ∀ f ∈ fs, k ∉ f.1.names := by
    induction fs with
    | nil => simp [lacks]
    | cons f fs ih =>
      obtain ⟨h, _⟩ := f; rw [List.forall_mem_cons, ← ih]
      cases h <;> simp only [lacks, Head.names, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, List.mem_singleton, List.not_mem_nil, not_false_iff, true_and, Prod.ext_iff] <;> exact and_congr_left' (by omega)
  simp only [merge, mergeFast, fresh, mem_names, List.all_eq_true, one, not_exists, not_and]

/-! ## Hashes -/

def Aff.key (a : Aff) : UInt64 := a.ms.foldl (fun h m => mixHash h (hash m.2.name)) (hash a.c)
def keyOf : ℕ → List Factor → UInt64 → UInt64
  | n + 1, f :: fs, h => keyOf n fs (f.2.foldl (fun h a => mixHash h a.key) (mixHash h (hash f.1.key)))
  | _, _, h => h
instance : Hashable Claim := ⟨fun c => match c.terms with
  | t :: u :: _ => keyOf 4 u.fs (keyOf 4 t.fs (hash t.coef)) | [t] => keyOf 4 t.fs (hash t.coef) | [] => 0⟩
instance : Hashable Debt := ⟨fun | .late _ o | .over o | .third _ o => mixHash (hash o.c) (hash (o.now + 4096 * o.c.terms.length)) | .ranged x => hash (⟨[], x.terms⟩ : Claim) | d => hash d.ids⟩
instance : Hashable Fact := ⟨fun | .is i _ | .luck (.late _ i _) | .luck (.settle i _) | .luck (.third _ i _) | .luck (.round _ _ i ..) | .luck (.net i ..) => hash i | .luck (.foldCells all) => hash (all.map (·.M)) | .luck (.prime q _ _ _ L) => hash (q + L) | .isRef t => hash t.T | .implies src _ L => mixHash (hash src) (hash L.gives.claims) | .forced i .. => hash i | f => hash f.ids⟩
def Cross.stepped (back : Bool) (o : Over) (beside : List Over) (xs : List Step) : Option (Props × Props) := let cs := beside.map (·.c)
  (xs.foldlM (Step.ask o.now (· ∈ cs) (cs.filterMap unitOf)) o.c).bind fun c => let o' := if c.terms = [] then [] else [Debt.over { o with c }]
    when ((∀ b ∈ beside, b.now ≤ o.now ∧ b.given ⊆ o.given) ∧ (back → ∀ x ∈ xs, !x matches .round _)) ⟨[], (if back then [.over o] else o') ++ beside.map .over⟩ ⟨[], if back then o' else [.over o]⟩
/-- A rule, on a set of facts. -/
def Rule.quick (book : Book) (facts : Std.HashSet Fact) : Rule → Option (Props × Props)
  | .cross (.steps back o beside xs) => Cross.stepped back o beside xs
  | .exact q (.shared (.steps back o beside xs)) => (Cross.stepped back o beside xs).map (Prod.map (.late q) (.late q))
  | .third log (.shared (.steps back o beside xs)) => (Cross.stepped back o beside xs).map (Prod.map (.third log) (.third log))
  | r => r.apply book facts
theorem Rule.quick_ok {book facts} {l : List Fact} {r : Rule} {q} (sub : ∀ f, facts.contains f ↔ f ∈ l) (h : r.quick book facts = some q) : r.apply book l = some q := by
  have steps {back o beside xs q} (l : List Fact) (h : Cross.stepped back o beside xs = some q) : (Cross.steps back o beside xs).apply l = some q := by
    obtain ⟨c, a, b⟩ := Option.bind_eq_some_iff.1 h
    refine Option.bind_eq_some_iff.2 ⟨c, ?_, b⟩
    generalize o.c = u at a ⊢; clear h b
    induction xs generalizing u with
    | nil => exact a
    | cons x xs ih => obtain ⟨v, e, a⟩ := Option.bind_eq_some_iff.1 a; exact Option.bind_eq_some_iff.2 ⟨v, Step.ask_ok (fun _ => of_decide_eq_true) e, ih _ a⟩
  unfold quick at h; split at h
  · exact steps l h
  · obtain ⟨u, a, rfl⟩ := Option.map_eq_some_iff.1 h; exact congrArg (Option.map _) (steps [] a)
  · obtain ⟨u, a, rfl⟩ := Option.map_eq_some_iff.1 h; exact congrArg (Option.map _) (steps [] a)
  simp only [Std.HashSet.contains_iff_mem] at sub
  clear * - sub h; rw [← h]
  cases r
  case cross r => cases r <;> simp only [apply, Cross.apply, sub]
  case exact q r => cases r <;> simp only [apply, Exact.apply, livesBy, sub]
  case third log r => cases r <;> simp only [apply, Third.apply, sub]
  all_goals simp only [apply, sub]
/-- Claims and debts as sets. -/
structure Heap where
  claims : Std.HashSet Claim := {}
  debts : Std.HashSet Debt := {}
namespace Heap
def has (b : Heap) (c : Claim) : Bool := !c.terms.isEmpty && b.claims.contains c
def add (b : Heap) (P : Props) : Heap := ⟨P.claims.foldl .insert b.claims, P.debts.foldl .insert b.debts⟩
def del (b : Heap) (P : Props) : Heap := ⟨P.claims.foldl .erase b.claims, P.debts.foldl .erase b.debts⟩
def Is (b : Heap) (P : Props) : Prop := (∀ c, b.has c ↔ c.terms ≠ [] ∧ c ∈ P.claims) ∧ ∀ d, b.debts.contains d ↔ d ∈ P.debts
def holds (b : Heap) (P : Props) : Bool := P.claims.all b.has && P.debts.all b.debts.contains
theorem inserts {α : Type} [DecidableEq α] [Hashable α] (l : List α) (s : Std.HashSet α) (a) : (l.foldl .insert s : Std.HashSet α).contains a ↔ a ∈ l ∨ s.contains a := by
  induction l generalizing s <;> simp_all [-Std.HashSet.contains_iff_mem]; tauto
theorem erases {α : Type} [DecidableEq α] [Hashable α] (l : List α) (s : Std.HashSet α) (a) : (l.foldl .erase s : Std.HashSet α).contains a ↔ a ∉ l ∧ s.contains a := by
  induction l generalizing s <;> simp_all [-Std.HashSet.contains_iff_mem]; tauto
variable {b : Heap} {P Q : Props}
theorem Is.add (h : b.Is P) (Q) : (b.add Q).Is (P.add Q) ∧ (b.add Q).Is (Q.add P) := by
  have := h.1
  simp only [Is, has, Heap.add, Props.add, Bool.and_eq_true, inserts, h.2 _, List.mem_append, Bool.not_eq_true', List.isEmpty_eq_false_iff] at this ⊢
  grind
theorem Is.del (h : b.Is P) (Q) : (b.del Q).Is (P.without Q) := by
  have := h.1
  simp only [Is, has, Heap.del, Props.without, Bool.and_eq_true, erases, h.2 _, List.mem_filter, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq] at this ⊢
  grind
theorem is_new (P : Props) : (add {} P).Is P := by simpa [Props.add] using (Is.add (b := {}) (P := {}) (by simp [Is, has]) P).1
theorem Is.holds (h : b.Is P) (e : b.holds Q) : Q.sub P := by
  simp only [Heap.holds, Bool.and_eq_true, List.all_eq_true, h.1 _, h.2 _] at e
  exact ⟨fun c a => (e.1 c a).2, e.2⟩
end Heap

/-! ## Errors in units of 2 ^ -256, rounded up -/

def units (q : ℕ × ℚ≥0) : ℕ := q.2.num * 2 ^ 256 / (q.2.den * 2 ^ q.1) + 1
theorem le_units (q : ℕ × ℚ≥0) : q.2 / 2 ^ q.1 ≤ units q / 2 ^ 256 := by
  have h : 0 < q.2.den * 2 ^ q.1 := by have := q.2.den_pos; positivity
  rw [← q.2.num_div_den, div_div, div_le_div_iff₀ (by exact_mod_cast h) (by positivity)]
  exact_mod_cast (Nat.lt_mul_div_succ _ h).le.trans_eq (mul_comm _ _)
/-- The largest and the sum. -/
def tally (l : List (ℕ × ℚ≥0)) : ℕ × ℕ := l.foldl (fun a q => let u := units q; (max a.1 u, a.2 + u)) (0, 0)
theorem tally_ok (l : List (ℕ × ℚ≥0)) : (∀ e ∈ l.map fun q => (q.2 / 2 ^ q.1 : ℚ≥0), e ≤ ((tally l).1 : ℚ≥0) / 2 ^ 256) ∧ (l.map fun q => (q.2 / 2 ^ q.1 : ℚ≥0)).sum ≤ ((tally l).2 : ℚ≥0) / 2 ^ 256 := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l q ih =>
    simp only [tally, List.foldl_append, List.map_append, List.forall_mem_append, List.sum_append, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil,
      List.forall_mem_singleton, List.sum_singleton, Nat.cast_add, add_div] at ih ⊢
    exact ⟨⟨fun e a => (ih.1 e a).trans (by gcongr; simp), (le_units q).trans (by gcongr; simp)⟩, add_le_add ih.2 (le_units q)⟩
end KL
