-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The commit proof of a class is cut finely at once. -/
import Run.Classes
namespace Readable.Kernel
open Lean Meta Elab Term Command
section
open List
variable {m : Type → Type} [Monad m] {α β : Type}
def mapRun (f : α → m β) (l : List α) : m (List β) := l.mapM f
def mapRuns (f : α → m β) (l : List α) : m (List β) := (range (l.length / 320 + 1)).flatMapM fun i => mapRun f ((l.drop (320 * i)).take 320)
theorem mapRuns_eq [LawfulMonad m] : @mapRuns m _ α β = List.mapM := by
  funext f l; have : l.length < 320 * (l.length / 320 + 1) := by omega
  unfold mapRuns mapRun; generalize l.length / 320 + 1 = k at *
  induction k generalizing l with | zero => omega | succ k ih =>
    cases k; · simp [take_of_length_le this.le]
    have := ih (l.drop 320) (by simp; omega); have e g (u : List ℕ) : (u.map .succ).flatMapM (m := m) (β := β) g = u.flatMapM (g ·.succ) := by induction u <;> simp [*]
    rw [range_succ_eq_map, flatMapM_cons, e]; simp only [drop_drop, Nat.mul_succ, Nat.add_comm _ 320] at this ⊢; rw [this, ← mapM_append]; simp
def joined (l : List (List α)) := l.flatten
def folding (f : α → β → α) (a : α) (l : List β) := l.foldl f a
def parted (l : List (α × β)) := l.unzip
def indexed (f : ℕ → α → β) (l : List α) := l.mapIdx f
def zipped (f : ℕ → α → β) (l : List α) := l.zipIdx.map fun x => f x.2 x.1
def inShort (l : List β) (f : β → m PUnit) : m PUnit := (range (l.length / 56 + 1)).forM fun i => forRun ((l.drop (56 * i)).take 56) f
theorem inShort_eq [LawfulMonad m] : @List.forM m _ β = inShort := by
  funext l f; have : l.length < 56 * (l.length / 56 + 1) := by omega
  unfold inShort forRun; generalize l.length / 56 + 1 = k at *
  induction k generalizing l with | zero => omega | succ k ih =>
    cases k; · simp [take_of_length_le this.le]
    have := ih (l.drop 56) (by simp; omega)
    rw [range_succ_eq_map]; simp only [forM_eq_forM, forM_cons, forM_map, drop_drop, Nat.mul_succ, Nat.add_comm _ 56] at this ⊢; simp [← this, ← forM_append]
/-- Terms are handed on one by one. -/
def spread (script : List (List ℕ)) := script.flatMap fun | 3 :: l@(_ :: _ :: _) => l.map ([3, ·]) | l => [l]
def alongScript (f : β → List ℕ → m β) (b : β) (l : List (List ℕ)) : m β := forIn (Runs.pieces 64 ((spread l).length / 64) (spread l)) b fun a b => .yield <$> Runs.along f b a
theorem alongScript_eq [LawfulMonad m] {f : β → List ℕ → m β} {g : ℕ → m PUnit} (h : ∀ b l, f b (3 :: l) = l.forM g >>= fun _ => pure b) : alongScript f = List.foldlM f := by
  have e k : ∀ l b, List.foldlM (List.foldlM f) b (Runs.pieces 64 k l) = List.foldlM f b l := by induction k <;> intro l b <;> simp [Runs.pieces, *, ← foldlM_append]
  have u (l : List ℕ) b : List.foldlM f b (l.map ([3, ·])) = f b (3 :: l) := by induction l <;> simp_all
  funext b l; refine .trans (by simp [alongScript, Runs.along, e]) (?_ : List.foldlM f b (spread l) = _)
  unfold spread; induction l generalizing b; rfl
  rw [flatMap_cons, foldlM_append, foldlM_cons]; congr 1; split; exacts [u .., by simp, funext ‹_›]
noncomputable section
def byPivot (key : β → ℕ) (k : ℕ) : List β → List β := Nat.rec (·.sortBy (key · ≥ key ·)) (fun _ r l => l.casesOn [] fun a t => now (key a) fun n =>
  let low := (a :: t).filter (key · ≤ n); r ((a :: t).filter (n < key ·)) ++ ((low.filter (n - 1 < key ·)).sortBy (key · ≥ key ·) ++ r (low.filter (key · ≤ n - 1)))) k
theorem byPivot_eq (key : β → ℕ) (k l) : byPivot key k l = l.sortBy (key · ≥ key ·) := by
  simp only [byPivot, now_eq]; induction k generalizing l; rfl
  cases l; rfl; simp only [*, ← sort_split]
def sift (l : List (ℕ × ℕ)) : ℕ → List ℕ × List (ℕ × ℕ) := List.rec (fun _ => ([], [])) (fun x _ r held =>
  if held = 0 ∨ held + x.1 ≤ atOnce then now (held + x.1) fun n => (x.2 :: (r n).1, (r n).2) else ((r held).1, x :: (r held).2)) l
def sifted (k : ℕ) : List (ℕ × ℕ) → List (List ℕ) := Nat.rec (fun _ => []) (fun _ r l => l.casesOn [] fun a t => (sift (a :: t) 0).1 :: r (sift (a :: t) 0).2) k
theorem sifted_eq : inMoves = sifted := by
  funext k l; induction k generalizing l <;> cases l; iterate 3 rfl
  rename_i ih a t; show _ = ([] ++ (sift (a :: t) 0).1) :: sifted _ ([] ++ (sift (a :: t) 0).2); rw [inMoves, ← ih]
  generalize a :: t = l
  suffices ∀ u v n, (fun x : _ × _ × ℕ => (x.1, x.2.1)) (l.foldl _ (u, v, n)) = (u ++ (sift l n).1, v ++ (sift l n).2) from congrArg (fun x => x.1 :: inMoves _ x.2) (this _ _ 0)
  induction l <;> intro u v n <;> simp only [sift, foldl, now_eq, append_nil] at *; split <;> simp only [*, append_assoc, singleton_append]
def movesOf (trees : List (ℕ × ℕ × ℕ)) : List (List ℕ) := nowAll (nowBoth (nowBoth now (nowBoth now now)) now) trees.zipIdx fun all =>
  (range (trees.foldl (max · ·.2.2) 1)).reverse.flatMap fun level => let due := byPivot (·.1.2.1) 999 (all.filter (level ≤ ·.1.2.2 - 1))
    sifted due.length (due.map fun ((points, leaves, _), i) => (points * leaves / 2 ^ level, i))
def placeIn (l : List (ℕ × ℕ)) (i : ℕ) : Option ℕ := now i fun i => ((nearBy (·.1) i 10 l).filter (·.1 = i)).head?.map (·.2)
theorem placeIn_eq (l : List ℕ) (i) : placeIn l.zipIdx i = if i ∈ l then some (l.idxOf i) else none := by
  rw [placeIn, now_eq]; dsimp only; rw [filter_nearBy _ _ (by simp), ← Nat.zero_add (idxOf ..)]; generalize 0 = n
  induction l generalizing n with | nil => rfl | cons a l ih => by_cases e : a = i <;> simp [-head?_filter, e, ih, eq_comm (a := i), Nat.add_assoc, Nat.add_comm 1]
theorem placed (l : List ℕ) (i) (a : β) (f) : (placeIn l.zipIdx i).elim a f = if i ∈ l then f (l.idxOf i) else a := by rw [placeIn_eq]; split <;> rfl
#derive quick.behind := (fun {α : Type} (f : List α → List α) (n : ℕ) (l : List α) => List.modifyTailIdx.go f n l)
def removing (l : List β) (places : List ℕ) : List β := now (places.foldr min places.head!) fun k => quick.behind (Quick.without · (bits places >>> k)) k l
theorem removing_eq (l : List β) (p : List ℕ) : removing l p = (l.zipIdx.filter (·.2 ∉ p)).map (·.1) := by
  have : ∀ i ∈ p, 0 + p.foldr min p.head! ≤ i := by generalize p.head! = a; induction p <;> grind
  rw [removing, now_eq, ← quick.behind.eq]; refine (modifyTailIdx_eq_take_drop _ rfl ..).trans ?_
  simp only [Quick.without_eq, ← has_eq, has_mem, decide_not]; generalize foldr .. = k at *
  obtain e | e := Nat.le_total k l.length
  all_goals conv_rhs => rw [← take_append_drop k l, zipIdx_append, filter_append, map_append, filter_eq_self.2 (by grind [mem_zipIdx]), zipIdx_map_fst]
  exacts [by simp [e], by simp [drop_of_length_le e]]
def takingBy (places : List ℕ) : F (List Term) := do
  require (places.Nodup ∧ places.all (beyond (← get).waiting)) "no such term"
  modifyGet fun s => (places.map (s.waiting[·]!), { s with waiting := removing s.waiting places })
end
end
#plain Degrees
def treesMove := treeMoves
run_meta copies [``movesOf, ``zipped]
noncomputable def indexed.quick := @zipped.quick
theorem indexed.quick_eq : @indexed = @quick := .trans (by funext; exact List.mapIdx_eq_zipIdx_map) zipped.quick_eq
noncomputable def treesMove.quick := movesOf.quick
theorem treesMove.quick_eq : treesMove = quick := .trans (by funext; simp only [movesOf, now_eq, nowAll_eq, nowBoth_eq, byPivot_eq, ← sifted_eq]; rfl) movesOf.quick_eq
/-- Functions under names of their own, with other loops. -/
def again (l same : List Name) : MetaM Unit := do
  for lower in same do addAndCompile (.defnDecl { ← getConstInfoDefn lower with name := lower ++ `again, all := [lower ++ `again], value := mkConst lower })
  for (n, i) in l.zipIdx do
    let d ← getConstInfoDefn n; let own := [(``List.flatten, ``joined), (``List.foldl, ``folding), (``List.unzip, ``parted), (``List.mapIdx, ``indexed), (``treeMoves, ``treesMove)] ++ (same ++ l).map fun n => (n, n ++ `again)
    let value := d.value.replace fun e => if i = 3 ∧ e.isAppOfArity ``List.foldlM 4 then mkAppN (mkConst ``alongScript) e.appFn!.getAppArgs else
      (e.constName?.bind (List.lookup · (if i < 2 then [(``List.mapM, ``mapRuns)] else own))).map mkConst
    addAndCompile (.defnDecl { d with name := n ++ `again, all := [n ++ `again], value })
def opening := [``sumcheck, ``commitWords, ``followLine, ``follow, ``moveAlive, ``move, ``reduce, ``reducePlain, ``flush, ``descendTrees,
  ``followChosen, ``descend, ``bringToRows, ``openKept, ``prove]
run_meta again (opening.insertIdx 4 ``advisedOperands) [``lowerTrees, ``takeTerms]
theorem alive : @moveAlive.again = @moveAlive := by unfold moveAlive.again sumcheck.again; simp only [mapRuns_eq]; rfl
noncomputable def lowering (trees : List Products) (l : List ℕ) : O (List Products) := nowAll (nowBoth now now) l.zipIdx fun places => now trees.length fun n => do
  require ((distinct l 0 || l.Nodup) && l.all (· < n)) "trees"
  hint "children" (l.map (trees[·]!))
  let left := (← move.again (l.map (trees[·]!.summand (← cards)))).left
  trees.zipIdx.mapM fun (t, i) => (placeIn places i).elim (pure t) fun j => t.lowered left[j]!
run_meta copies [``lowering, ``takingBy]
noncomputable def _root_.Readable.takeTerms.again.quick := takingBy.quick
theorem _root_.Readable.takeTerms.again.quick_eq : takeTerms.again = takeTerms.again.quick := .trans (by funext; simp only [takingBy, removing_eq, funext (beyond_eq _)]; rfl) takingBy.quick_eq
noncomputable def _root_.Readable.lowerTrees.again.quick := lowering.quick
theorem _root_.Readable.lowerTrees.again.quick_eq : lowerTrees.again = lowerTrees.again.quick := .trans (by
  funext t l; have : (distinct l 0 || l.Nodup) = decide l.Nodup := by cases e : distinct l 0 <;> simp; exact (distinct_ok e).1
  unfold lowering move.again lowerTrees.again; simp only [now_eq, nowAll_eq, nowBoth_eq, this, placed, alive, lowerTrees, Bool.decide_and, Bool.decide_eq_true]; rfl) lowering.quick_eq
def Opened : Prop := @flush = @flush.again
def Proved : Prop := @prove = @prove.again
def Lowered : Prop := @descendTrees = @descendTrees.again
def Closed : Prop := @List.forM F _ Words = inShort
def Claimed : Prop := @List.forM F _ (Products × Products × (Products → F Unit)) = inShort
theorem reopened : Opened := by unfold Opened flush.again reducePlain.again reduce.again; rw [alive]; rfl
theorem advised : @commitWords = @commitWords.again := by unfold commitWords.again; simp only [mapRuns_eq]; rfl
theorem followed : @follow = @follow.again := by funext a _ b c; have := fun k => alongScript_eq (f := followLine.again a b c k) fun _ _ => rfl; unfold follow.again; simp only [this]; rfl
theorem proved : Proved := by
  unfold Proved prove.again openKept.again bringToRows.again descend.again followChosen.again; rw [← advised, ← followed, ← reopened]; rfl
theorem lowered : Lowered := rfl
theorem closed : Closed := inShort_eq
theorem claimed : Claimed := inShort_eq
def Dropped : Prop := @Functor.discard I Sheet _ = fun x => x >>= fun _ => pure ()
theorem dropped : Dropped := funext fun _ => by simp [Functor.discard, map_const]
attribute [irreducible] parted
def finely (x : Walk.Plan) (pre : Name) (own : Name → Name) : Walk.Plan :=
  { x with waits := false, smaller := [``lowerTrees, ``followLine].map (own · ++ `again) ++ x.smaller
           facts := ``Dropped :: [`Opened, `Proved, `Lowered, `Closed, `Claimed, `OnTensors].map (pre ++ ·), cut := ``mapRun :: [``openKept, ``bringToRows, ``advisedOperands].map (own · ++ `again) ++ x.cut
           once := x.once ++ [``joined, ``folding, ``parted, own ``degrees], steering := ``OpeningStep :: x.steering }
elab "#cut_commit " n:ident K:term:max x:term:max choices:term:max : command => liftTermElabM <| patient do
  let text ← whnfR (← instantiateMVars (← elabTermAndSynthesize x none)); let choices ← elabTermAndSynthesize choices none
  unsafe Walk.cutClaim n.getId (mkApp6 (mkConst ``GivesOr) (mkConst ``tests) (mkConst ``no_test) text choices (← Walk.someProgram) (← Walk.someProgram))
    [(`model, ← elabTermAndSynthesize K none), (`choices, choices)] (finely classes `Readable.Kernel id)
end Readable.Kernel
