-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A commit proof with a further step behind the constraints of each oracle, for soundness and completeness alike. -/
import Direct.CommitSteps
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Products Once Model
variable [Setting] [M : Outline]
local notation "c" => cardCount
def Front.restWith (oracles : List (List Shape × Kept.V)) (after : ℕ → FV Unit) (y : Front) : FV Tie.V :=
  let x := y.1.2; let trees := treesOf x y.2.2.1.1 y.2.2.1.2
  do bringToRows.V trees after x.advice (← (y.1.1.zip (oracles.map (·.2))).foldlM (openKept.V trees after) x.rules.toList)
     y.2.1.forM fun w => StateT.lift (fromO (Words.close.V w))
     pure y.2.2.2
theorem proveFormat_with (f oracles format after d) : proveFormat.V f oracles format after d = fromP (stateFormat.V oracles format) >>= fun x =>
    fromO (frontFrom f oracles (pure x)) >>= fun y => y.restWith oracles (after x.2.1) (y.state oracles d) := by
  have a (l : NumberedKept) : (l.forM fun q => registerRows.V q.2 (.inl (q.1.2, q.1.1))) = StateT.modifyGet fun d => ((), registered d l) := by
    induction l with
    | nil => rfl
    | cons q l ih => rw [List.forM, ih]; rfl
  have b β (y : β) : (StateT.lift (.lift (.lift (.lift (.lift (.lift (pure y)))))) : FV β) = pure y := rfl
  have b' β (y : β) : (StateT.lift (pure y) : OV β) = pure y := rfl
  unfold proveFormat.V prove.V frontFrom Front.restWith treesOf membersOf
  simp only [a, Atom.counted.V, List.zip_map_left, List.mapM_map, List.map_map, Function.comp_def, decide_eq_true_eq, List.all_eq_true, List.forall_mem_map, Prod.map, id,
    b, pure_bind, List.mapM_pure]
  simp only [b', pure_bind]
  have step {α} {m : OV α} {k : α → FV Tie.V} {g : α → OV Front} {h d} (e : ∀ y, k y d = fromO (g y) >>= h) :
      (StateT.lift (fromO m) >>= k) d = fromO (m >>= g) >>= h := congrArg (fromO m >>= ·) (funext e)
  have set {u : Descent.V → Descent.V} {k : Unit → FV Tie.V} {d z} (e : k () (u d) = z) : (StateT.modifyGet (fun d => ((), u d)) >>= k) d = z := e
  have first {α} {m : V α} {k : α → FV Tie.V} {g d} (e : ∀ y, k y d = g y) : (StateT.lift (fromP m) >>= k) d = fromP m >>= g := by
    obtain rfl : g = fun y => k y d := (funext e).symm
    rfl
  exact first (fun _ => set (step fun _ => step fun _ => step fun _ => set (step fun _ => step fun _ => step fun _ => rfl)))
variable [Walk] {I I' I'' : Order} {leaves : Tabs F → ℕ → Leafage} {trees : TreesV} {d d₀ : Descent.V} {w : W} {r : Rider} {idle : OV Unit → Prop}
  {after : ℕ → FV Unit}
/-- The step leads from I to I'. -/
def Hooks (d₀ : Descent.V) (I I' : Order) (m : FV Unit) : Prop := ∀ d w r, d₀.Near d → StandsOn I d w r →
  Goes m d w fun _ d' w' => d.Like d' ∧ StandsOn I' d' w' r
theorem goes_bringHooked {oracle due} (B : Bears I'' leaves trees idle) (down : Lowers d₀ I I' due) (hook : Hooks d₀ I' I'' (after oracle)) (near : d₀.Near d)
    (s : StandsOn I d w fun θ => r θ + treesOn leaves trees oracle θ) :
    Goes (bringToRows.V trees after oracle due) d w fun _ d' w' => d₀.Near d' ∧ StandsOn I'' d' w' r := by
  unfold bringToRows.V
  refine (down _ _ _ near s).then fun _ d w ⟨n, s⟩ => (hook _ _ _ (near.trans n) s).then fun _ d w ⟨l, s⟩ => ?_
  generalize e : (trees.filter (·.1 = oracle)).flatMap (·.2) = own
  have claims p (m : p ∈ own) := let ⟨q, a, b⟩ := List.mem_flatMap.1 (e ▸ m); B.claims q (List.mem_of_mem_filter a) p b
  refine .bind (.lift (Walk.mono (B.down _ _ (fun θ => r θ + d.owed θ) (List.forall_mem_map.2 fun p m => (claims p m).1)
    (same_rider s.2.2 fun θ => ?_)) fun ts w ⟨⟨like, ended⟩, i⟩ => ?_))
  · rw [add_right_comm]; simp [← e, treesOn, allWorth, List.flatMap_def, List.sum_flatten, Function.comp_def]
  rw [List.forall₂_map_left_iff] at like
  refine (Adds.forM (fun q θ => q.1.worth c (q.1.own (leaves θ))) (fun q m => (claims _ (List.of_mem_zip m).2).2 _ (List.forall₂_zip like.flip m)
    (ended _ (List.of_mem_zip m).1)) d w r ⟨s.1, s.2.1, same_rider i fun θ => ?_⟩).mono fun _ _ _ q => ⟨((near.trans n).like l).like q.1, q.2⟩
  rw [add_right_comm, allWorth]; nth_rw 1 [← List.map_fst_zip (l₂ := own) like.length_eq.ge]; rw [List.map_map]; rfl
/-- **Oracle by oracle.** J is the invariant while these constraints and these oracles' steps are still to come. -/
theorem goes_hooked {J : List Tensor.V → List ℕ → Order} {rules advice} {oracles : List (ℕ × Kept.V)} {words : List Words} {copy : Tie.V}
    (B : ∀ l k, Bears (J l k) leaves trees idle) (down : ∀ l k due later, due ⊆ rules → l ⊆ due ++ later → Lowers d₀ (J l k) (J later k) due)
    (hook : ∀ l o k, Hooks d₀ (J l (o :: k)) (J l k) (after o)) (kept : ∀ q ∈ oracles, idle (Kept.close.V q.2))
    (closes : ∀ y, idle (Words.close.V y)) (apart : (advice :: oracles.map (·.1)).Nodup) (all : ∀ q ∈ trees, q.1 ∈ advice :: oracles.map (·.1))
    (s : StandsOn (J rules (oracles.map (·.1) ++ [advice])) d₀ w fun θ => r θ + (trees.map fun q => allWorth c (q.2.map (·.1)) (leaves θ)).sum) :
    Goes (do bringToRows.V trees after advice (← oracles.foldlM (openKept.V trees after) rules)
             words.forM fun y => StateT.lift (fromO (Words.close.V y))
             pure copy) d₀ w fun b d w => b = copy ∧ StandsOn (J [] []) d w r := by
  refine (Goes.foldlM (fun done l d w => l ⊆ rules ∧ d₀.Near d ∧ StandsOn (J l ((oracles.drop done.length).map (·.1) ++ [advice])) d w fun θ =>
      r θ + treesOn leaves trees advice θ + ((oracles.drop done.length).map (treesOn leaves trees ·.1 θ)).sum) ⟨fun _ => id, .refl, s.congr fun θ => ?_⟩ ?_).then
    fun l d w ⟨sub, n, s⟩ => ?_
  · rw [← sum_byKey apart all]; simp [treesOn, Function.comp_def, add_assoc]
  · rintro done q rest l d w rfl ⟨sub, n, s⟩
    unfold openKept.V; rw [List.drop_left] at s
    refine (goes_bringHooked (r := fun θ => r θ + treesOn leaves trees advice θ + (rest.map (treesOn leaves trees ·.1 θ)).sum) (B _ _)
      (down l _ _ (l.filter (q.1 ∉ Tensor.reads.V ·)) (List.Subset.trans (List.filter_subset_self _) sub) fun a m => by simp [m, em]) (hook _ _ _) n
      (s.congr fun θ => by rw [List.map_cons, List.sum_cons, ← add_assoc, add_right_comm])).then fun _ d w ⟨n, s⟩ => ?_
    goes
    refine goes_idle ((B _ _).idle _ (kept q (by simp))) s fun _ _ s => .bind (.bind (goes_idle (B _ _).flush s fun _ _ s => .pure (.pure
      ⟨List.Subset.trans (List.filter_subset_self _) sub, n, by simpa using s⟩)))
  rw [List.drop_length] at s
  refine (goes_bringHooked (r := r) (B [] []) (down l _ l [] sub (by simp)) (hook _ _ _) n (s.congr (by simp))).then fun _ d w ⟨_, s⟩ => ?_
  exact (Goes.forM (fun _ d w => StandsOn (J [] []) d w r) s fun _ y _ _ _ _ s => goes_idle ((B _ _).idle _ (closes y)) s fun _ _ => id).then
    fun _ _ _ s => .pure ⟨rfl, s⟩
end Readable.Direct
