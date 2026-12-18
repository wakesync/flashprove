-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainSwap.lean: two first attempts that show the same moves give near steps under fresh salts. After Star.swap. -/
import KL.KitsTrail
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Again.Hop
open VerifiableInference Ride Counted Star Kits
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
open Function
/-! ## Rows of a table of salts -/
def tab : List (ℕ × ℕ) → PMF (ℕ × ℕ → Bytes)
  | [] => PMF.pure fun _ => littleEndian 32 0
  | i :: l => (tab l).bind fun t => (lawOf (drawBytes 32)).map (update t i)
def rowOf (g : ℕ) (l : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) := l.filterMap fun i => if i.1 = g then some i.2 else none
theorem rows_law {length : ℕ × ℕ × ℕ → ℕ} {g g'} (ne : g ≠ g') (long : ∀ i, length (g, i) = 32 ∧ length (g', i) = 32) : ∀ l,
    (tableOver length l).map (fun σ => (fun i => σ (g, i), fun i => σ (g', i))) = (tab (rowOf g l)).bind fun a => (tab (rowOf g' l)).map (a, ·)
  | [] => by simp only [tableOver, rowOf, List.filterMap_nil, tab, PMF.pure_map, PMF.pure_bind, long]
  | (j₀, i) :: l => by
    have up (σ : Salts) (x g) : (fun j => update σ (j₀, i) x (g, j)) = if j₀ = g then update (fun j => σ (g, j)) i x else fun j => σ (g, j) := funext fun j => by
      split
      · subst j₀; by_cases e : j = i
        · subst e; simp
        · rw [update_of_ne e, update_of_ne (by simpa using e)]
      · exact update_of_ne (fun e => ‹¬_› (Prod.mk.inj e).1.symm) ..
    have ih := rows_law ne long l
    rw [tableOver, PMF.map_bind]
    simp only [PMF.map_comp, comp_def, up]
    refine Eq.trans (b := ((tableOver length l).map fun σ => (fun i => σ (g, i), fun i => σ (g', i))).bind fun y => (lawOf (drawBytes (length (j₀, i)))).map fun x => (if j₀ = g then update y.1 i x else y.1, if j₀ = g' then update y.2 i x else y.2)) (by rw [PMF.bind_map]; rfl) ?_
    rw [ih]
    by_cases a : j₀ = g
    · subst a
      simp only [rowOf, List.filterMap_cons, if_true, if_neg ne, tab, (long i).1, PMF.map, PMF.bind_bind, PMF.pure_bind, comp_def]
      exact congrArg _ (funext fun _ => PMF.bind_comm ..)
    by_cases b : j₀ = g'
    · subst b; simp only [rowOf, List.filterMap_cons, if_true, if_neg a, tab, (long i).2, PMF.map, PMF.bind_bind, PMF.pure_bind, comp_def]
    simp only [rowOf, List.filterMap_cons, if_neg a, if_neg b, PMF.map, PMF.bind_bind, PMF.pure_bind, comp_def, PMF.bind_const]
theorem rowOf_all (g) (lt : g < 8) (l : List (ℕ × ℕ)) : rowOf g (List.range 8 ×ˢ l) = l := by
  have one k : rowOf g (l.map (k, ·)) = if k = g then l else [] := by rw [rowOf, List.filterMap_map]; split <;> simp [comp_def, *]
  have app (a b) : rowOf g (a ++ b) = rowOf g a ++ rowOf g b := List.filterMap_append
  simp only [List.range_succ, List.range_zero, SProd.sprod, List.product, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, app, one]
  interval_cases g <;> simp
/-- Both halves of a table are as two tables. -/
theorem halves (trees leaves) : (saltLaw trees leaves 32).map (fun σ => (fun i => half false σ (2, i), fun i => half true σ (2, i))) =
    (saltLaw trees leaves 40).bind fun a => (saltLaw trees leaves 40).map fun b => (fun i => a (2, i), fun i => b (2, i)) := by
  have one : (saltLaw trees leaves 40).map (fun σ i => σ (2, i)) = tab (List.range trees ×ˢ List.range leaves) := by
    have := congrArg (PMF.map Prod.fst) (rows_law (g := 2) (g' := 6) (length := fun i => if i.1 = 0 then 40 else 32) (by decide) (fun _ => ⟨rfl, rfl⟩) (List.range 8 ×ˢ List.range trees ×ˢ List.range leaves))
    simp only [PMF.map_comp, PMF.map_bind, comp_def, rowOf_all 2 (by decide)] at this
    exact this.trans ((congrArg _ (funext fun _ => PMF.map_const ..)).trans (PMF.bind_pure _))
  have := rows_law (g := 2) (g' := 6) (length := fun i => if i.1 = 0 then 32 else 32) (by decide) (fun _ => ⟨rfl, rfl⟩) (List.range 8 ×ˢ List.range trees ×ˢ List.range leaves)
  rw [rowOf_all 2 (by decide), rowOf_all 6 (by decide), ← one, PMF.bind_map] at this
  exact this.trans (congrArg _ (funext fun _ => PMF.map_comp ..))
/-! ## The swap -/
variable {α : Type} (trees leaves : ℕ) (τ : Tosses) (a b : ℕ)
/-- The moves along the coins, under fresh salts. -/
def fresh (s : Strategy ℕ α) : RA (List Step) := (withSalts (.done ()) trees leaves 40).bind fun σ => (steps τ a b (s.salted (σ.2 ⟨2, ·⟩)) 0 []).asExperimentStep
variable (α) in
/-- Two attempts with salted trees that show the same moves. -/
structure Pair (moves asks : ℕ) where
  s : Bool → Strategy ℕ (α × Bool)
  (A B : Bool → TreeShape × Leaves)
  neat : ∀ x, ∃ shapes, FitTable shapes trees leaves ∧ Neat (s x) none [(a, (A x).1), (b, (B x).1)] shapes moves asks
  salted : ∀ x position, ((s x).play τ [(a, A x), (b, B x)] [] []).part position = none
  same : ∀ x, ((s x).play τ [(a, A x), (b, B x)] [] []).moves = ((s false).play τ [(a, A false), (b, B false)] [] []).moves
/-- A commitment to nothing. -/
def void : Stock := let shape : TreeShape := ⟨1, 0, .salted 0 false, false⟩
  ⟨ℕ, Unit, Unit, Unit, ⟨[], [], [], "", (a, shape), (a, shape), 1, 0, 0, Unit, fun _ _ _ _ => ([], []), "", [], b, 0, 0, fun _ _ _ _ => ([], []), fun _ _ => .reject, fun _ _ _ => true⟩,
    .done (), trees, leaves, fun _ _ => ⟨(), (), fun _ _ _ => ([], []), fun _ _ _ _ => ([0, 0], .done (([], fun _ => []), true))⟩, ()⟩
variable {trees leaves} (two : 2 ≤ trees ∧ 2 ≤ leaves)
def voidGood : (void trees leaves a b).Good 0 0 ⟨0, 0, 0, 1, 16, 0⟩ :=
  have few y d σ : Few ((void trees leaves a b).part.salted.release [] (((void trees leaves a b).committer y d).salted σ)) 16 fun a => Few (a.statement 1) 2 Any := by
    have c {n r} : ¬TreeShape.InFours ⟨1, n, r, false⟩ := fun c => Bool.false_ne_true c.1
    simp only [Committed.release, void, TreeShape.build, Committed.sealShape, c, List.range_one, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, if_false, levels_one]
    repeat refine ⟨by decide, fun _ => ?_⟩
    trivial
  { draw := trivial
    plain := ⟨nofun, nofun, rfl, rfl⟩
    table := ⟨two.1, two.2, Nat.le_of_succ_le two.2, Nat.le_of_succ_le two.2⟩
    small _ _ c := ⟨⟨rfl, trivial, fun _ => ⟨le_rfl, le_rfl, le_rfl⟩⟩, ⟨nofun, Nat.one_pos, trivial, Nat.one_le_two_pow, nofun, fun _ _ => rfl⟩,
      ⟨nofun, Nat.one_pos, trivial, Nat.one_le_two_pow, nofun, fun _ _ => show (digestBytes c.root ++ digestBytes c.point ++ []).length = 64 by simp [length_digestBytes]⟩,
      ⟨nofun, Nat.one_pos, trivial, Nat.one_le_two_pow, nofun, fun _ _ => rfl⟩, [], ⟨Nat.zero_le _, nofun⟩, trivial⟩
    even _ _ _ _ _ := trivial
    asks y d σ := ⟨Counted.mono (few y d σ) (fun _ _ => trivial) le_rfl, step (few y d σ) (fun _ k => step (a := 2) (P := Any) (step k (fun _ _ => done trivial) le_rfl) (fun _ _ => done trivial) le_rfl) (by decide)⟩
    offline c := PMF.pure ((((void trees leaves a b).committer () ()).held [] c).offline c.tosses)
    hides _ c _ _ := dominated_on _ (v := fun _ => (((void trees leaves a b).committer () ()).held [] c).offline c.tosses) ((PMF.map_const ..).subst (dominated_self _ _)) fun _ _ _ => ⟨trivial, rfl⟩
    salted _ _ _ _ := rfl
    drops _ _ := le_of_eq (ENNReal.tsum_eq_zero.2 fun _ => mul_eq_zero_of_right _ (if_pos rfl)) }
omit two in
theorem fresh_asks {s : Strategy ℕ α} {n} (few : ∀ t trees file, Few (s.run t trees file) n Any) : (fresh trees leaves τ a b s).QueryBound n :=
  Nat.zero_add n ▸ ManyProofsKit.qb_bind (withSalts_noQuery (by trivial) ..) fun _ => FewAlg.queryBound ((few_along τ a b _ 0 n ⟨[], 0, []⟩ [] [] (few_run few ..)).1 [])
include two in
/-- **The swap.** Without a pair nothing is made. -/
theorem swap {moves asks} (q) : let side (x : Bool) (z : Option (Pair α trees leaves τ a b moves asks)) := z.elim (.done []) fun z => fresh trees leaves τ a b (z.s x); Under q (swapError 0 moves asks q) (side false) (side true) := by
  intro side
  let P := Pair α trees leaves τ a b moves asks
  let v (z : P) x := (z.s x).play τ [(a, z.A x), (b, z.B x)] [] []
  let m (l : List (Move ℕ)) := spelt ((), skeleton a b l [])
  let F : Solo (void trees leaves a b) := ⟨Bool, Option P, Unit, fun _ => (), false, none, .done (), fun z x _ _ => z.elim (.done ((), true)) fun z => telling (m (v z x).moves) (along τ a b (z.s x) 0)⟩
  have facts (z : P) x := along_facts (τ := τ) (a := a) (b := b) (z.A x) (z.B x) (z.s x) [] [] 0 (z.neat x).choose_spec.2.regular nofun
  simp only [List.nil_append, exists_eq_left'] at facts
  have play (z : P) x d τ' l t : F.play (some z) x d τ' l t = ⟨retold a b (v z x).moves, ((), true), (v z x).sent⟩ := (facts z x).2.1 ..
  have fine : F.Fine ∅ 0 ⟨moves + 2, 2 * moves + 4, moves, 1, 16, asks + 2⟩ :=
    { tape := trivial
      form z x t := by
        obtain _ | z := z; · exact ⟨[], ⟨Nat.zero_le _, nofun⟩, fun _ => ⟨trivial, trivial, if_pos rfl, fun _ _ _ => done trivial, fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩⟩⟩
        obtain ⟨shapes, fit, neat⟩ := z.neat x
        have short : (v z x).moves.length ≤ moves ∧ _ := neat.short τ _
        have len := (retold_le a b (v z x).moves).trans (Nat.add_le_add_right short.1 2)
        refine ⟨shapes, fit, fun d => ⟨(along_form τ a b _ 0 _).2 neat.sends, ⟨nofun, ?_⟩, (along_form τ a b _ 0 []).1, few_telling (few_along τ a b _ 0 asks ⟨[], 0, []⟩ [] [] (neat.asks ..)).2, fun τ' l => ?_⟩⟩
        · simp only [ite_self, Bool.false_eq_true, if_false]; exact (facts z x).2.2.1 _
        rw [play]; exact ⟨len, (KL.states_le ..).trans (Nat.mul_le_mul_left 2 len), short.2⟩
      online z _ _ := PMF.pure (z.elim [] fun z => retold a b (v z false).moves)
      hides z x d τ' l _ _ := by
        obtain _ | z := z; · exact ⟨PMF.pure_map .., KL.unguessable_none fun _ _ => rfl⟩
        exact ⟨(PMF.pure_map ..).trans (by rw [play]; exact congrArg (PMF.pure <| retold a b ·) (z.same x)), KL.unguessable_none fun _ p => by rw [play]; exact z.salted x p⟩ }
  let f (y : Posted × Bytes) : RA (List Step) := .done (((decode (α := Unit) y.2).map (·.2)).getD [])
  have same x z h : (side x z).run h = ((F.one x z).bind f).run h := by
    rw [Ride.run_bind, Solo.one_run (voidGood a b two) fine x z h (fun _ o => z.elim [] fun z => code ((), (steps τ a b ((z.s x).salted (o.2 ⟨2, ·⟩)) 0 []).evaluate h)) fun d o _ long t => ?_]
    · simp only [f, PMF.bind_bind, PMF.bind_map, comp_def, RandomizedOracleAlgorithm.run, PMF.bind_const]
      obtain _ | z := z
      · simp only [Option.elim, decode_nil, PMF.bind_const]; rfl
      simp only [side, Option.elim, fresh, decode_code, Ride.run_bind, run_step, run_quiet h (fun _ _ => false) _ (withSalts_noQuery (program := .done ()) trivial ..)]; rfl
    obtain _ | z := z; · rfl
    obtain ⟨e, e'⟩ := (facts z x).2.2.2 h _ [] long .nil
    simp only [F, Option.elim, telling, Strategy.salted, Strategy.run, evaluate_bind]
    refine (e' ..).trans ?_
    simp only [code, List.filterMap_nil, List.flatMap_nil, List.append_nil, List.nil_append]
    erw [e]; rfl
  intro W V
  exact Under.through (c := 0) (Solo.under (voidGood a b two) fine le_rfl ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, le_rfl, Nat.le_add_left 1 _⟩ false true q) f (fun _ => trivial) (same false) (same true)
/-- As Under.each, with sizes and errors of their own. -/
theorem under_all {Z : Type} : ∀ {n q} {α : Fin n → Type} {a b : ∀ i, Z → RA (α i)} {c : Fin n → ℕ} {ε : Fin n → ℝ≥0∞}, (∀ i, Under (q + ∑ i, c i) (ε i) (a i) (b i)) → (∀ i z, (a i z).QueryBound (c i) ∧ (b i z).QueryBound (c i)) →
    Under q (∑ i, ε i) (fun z => each (a · z)) (fun z => each (b · z)) ∧ ∀ z, (each (a · z)).QueryBound (∑ i, c i) ∧ (each (b · z)).QueryBound (∑ i, c i)
  | 0, _, _, _, _, _, _, _, _ => ⟨fun _ _ _ _ _ _ _ _ _ => le_self_add, fun _ => ⟨trivial, trivial⟩⟩
  | m + 1, q, _, a, b, c, ε, u, few => by
    have ih := under_all (q := q + c 0) (a := fun i => a i.succ) (b := fun i => b i.succ) (c := fun i => c i.succ) (ε := fun i => ε i.succ) (fun i _ _ pre z k p p' v => u i.succ pre z k p p' (by rw [Fin.sum_univ_succ]; omega)) fun i => few i.succ
    refine ⟨fun pre z k p p' v w w' E => ?_, fun z => by rw [Fin.sum_univ_succ]; exact ⟨ManyProofsKit.qb_bind (few 0 z).1 fun _ => qb_done (ih.2 z).1 _, ManyProofsKit.qb_bind (few 0 z).2 fun _ => qb_done (ih.2 z).2 _⟩⟩
    have one := u 0 pre z (fun y x => (each fun i => a i.succ (z y)).bind fun rest => k y (Fin.cons x rest)) p (∑ i : Fin m, c i.succ + p') (by rw [Fin.sum_univ_succ]; omega) w (fun _ _ => ManyProofsKit.qb_bind (ih.2 _).1 fun _ => w' ..) E
    have more := ih.1 (pre.bind fun y => (b 0 (z y)).bind fun x => .done (y, x)) (z ·.1) (fun y rest => k y.1 (Fin.cons y.2 rest)) (p + c 0) p' (by omega) (ManyProofsKit.qb_bind w fun _ => qb_done (few 0 _).2 _) (fun _ _ => w' ..) E
    simp only [each, Ride.assoc] at one more ⊢
    rw [Fin.sum_univ_succ, add_comm (ε 0), ← add_assoc]
    exact one.trans (add_le_add more le_rfl)
end FlashProve.Compiler.Again.Hop
