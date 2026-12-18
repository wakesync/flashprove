-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainMany.lean: further tries on one copy, told by stand-ins that show the same. -/
import KL.AgainToyRun
import KL.AgainSwap
import KL.AgainMid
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
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail] {A : Life Report Tail} (F : Fixed A)
/-- Real or blank secrets, and a draw. -/
abbrev Pick (A : Life Report Tail) : Type := Bool × A.T.Randomness
instance : Nonempty (Pick A) := ⟨(false, A.any.1.1)⟩
section
variable (c : Bool) (s : List Bytes) (ρ : Pick A)
def view : Offline ℕ := ((F.held ρ.1 c ρ.2 s).offline (F.τ c)).at fun _ => ∅
def Kept : Prop := ((F.held ρ.1 c ρ.2 s).play (F.τ c)).result.2
/-- A kept try that shows this. -/
def standIn (v : Offline ℕ) : Pick A := Classical.epsilon fun ρ => Kept F c s ρ ∧ view F c s ρ = v
abbrev attempt := ((F.held ρ.1 c ρ.2 s).attempts false).2
variable {F c s ρ}
theorem standIn_ok (k : Kept F c s ρ) : let ρ' := standIn F c s (view F c s ρ); Kept F c s ρ' ∧ view F c s ρ' = view F c s ρ := Classical.epsilon_spec (p := fun x => Kept F c s x ∧ view F c s x = view F c s ρ) ⟨ρ, k, rfl⟩
/-- A kept try and its stand-in. -/
def pairOf {bounds sizes moves once asks} (good : A.Good bounds sizes moves once asks) (k : Kept F c s ρ) : Pair (Bytes × (ℕ → Bytes)) A.trees A.leaves (F.τ c) (A.part c).anchor.1 (A.part c).sealName moves once :=
  let at' (x : Bool) := bif x then standIn F c s (view F c s ρ) else ρ
  { s x := attempt F c s (at' x), A x := (F.held (at' x).1 c (at' x).2 s).anchor.2, B x := (F.held (at' x).1 c (at' x).2 s).sealed.2
    neat x := (good.neat ..).imp fun _ k => ⟨k.1, (k.2 _).1⟩
    salted x := (good.opened c _ _ _ s (F.coins c)).1
    same x := by cases x; exacts [rfl, congrArg (·.moves) (standIn_ok k).2] }
end
variable {m : ℕ} (υ : Fin (m + 1) → Bool → Tosses) (g : A.T.Randomness → A.T.Randomness → A.T.Randomness) (few : Countable A.T.Randomness)
abbrev try' (i : Fin (m + 1)) : Fixed A := { F with τ := υ i }
/-- All tries are drawn and kept; the first serves, and tells the stand-ins of the others. -/
abbrev many : Many A := { try' F υ 0 with
  R := Fin (m + 1) → A.T.Randomness, α := Fin m → Pick A, few := inferInstance, draw := each fun _ => A.bare.sample, first o := g (o 0) (o 0)
  More b o s := ∀ (i : Fin m) c, Kept (try' F υ i.succ) c s (b, g (o 0) (o i.succ))
  tell b c o s i := let G := try' F υ i.succ; standIn G c s (view G c s (b, g (o 0) (o i.succ))) }
variable {F υ g few} {bounds sizes moves once asks} (good : A.Good bounds sizes moves once asks) (r : Retry A g bounds m)
theorem keeps_iff {b o s} : (many F υ g few).Keeps b o s ↔ ∀ i c, Kept (try' F υ i) c s (b, g (o 0) (o i)) := (Fin.forall_fin_succ (P := fun i => ∀ c, Kept (try' F υ i) c s (b, g (o 0) (o i)))).symm
theorem at_none (f : Offline ℕ) (places) : (f.at places).at (fun _ => ∅) = f.at fun _ => ∅ := by simp [Offline.at]
include good r in
def fine (alike : ∀ i, (try' F υ i).Alike) : (many F υ g few).Fine bounds where
  quiet := qb_each (c := 0) fun _ => good.small.draws.1
  lands o m := by show g (o 0) (o 0) ∈ _; rw [(r.keeps _).1]; exact mem_each m 0
  law s := (r.law s (fun i => (try' F υ i).coins) (fun i c => A.seen c F.x (F.tails false c s) s (υ i c)) fun i c => A.answer c F.x (F.tails false c s) s (digestBytes (F.z c))).map
    fun f => (f 0, fun c i => standIn (try' F υ i.succ) c s ((f i.succ c).at fun _ => ∅))
  beside b s places starts small := by
    intro cut
    have := dominated_on (kept' := ((many F υ g few).Keeps b · s)) (v' := fun o => (cut fun c => ((many F υ g few).held b c o s).offline (υ 0 c), ((many F υ g few).tell b · o s)))
      (fun f : Fin (m + 1) → Bool → Offline ℕ => (f 0, fun c (i : Fin m) => standIn (try' F υ i.succ) c s ((f i.succ c).at fun _ => ∅)))
      (r.beside (F.secret b) (F.tails b · s) s (fun i => (try' F υ i).coins) places starts small) fun o _ k => ⟨keeps_iff.1 k, by simp only [at_none]; rfl⟩
    refine cast (congrArg _ ?_) this
    rw [PMF.map_comp, PMF.map_comp]
    refine congrArg₂ PMF.map (funext fun f => by simp only [Function.comp, at_none]; rfl) ?_
    cases b; · rfl
    exact congrArg₂ (r.law s _) (funext₂ fun i c => (alike i c s).1.symm) (funext₂ fun i c => (alike i c s).2.symm)
/-- Life.thin, with the moves given. -/
def thinWith (A : Life Report Tail) (c : Bool) (x : A.Secrets) (t : Tail) (r : A.T.Randomness × Salts) (s : List Bytes) (z : Digest) (τ : Tosses) (sealed : Bytes) (moves : DA (List Step)) : DA (Option ((Bytes × List Step) × (Bytes → Release ℕ))) := do
  let P := A.part c; let a := A.attempts c x t r s z false; let y := A.result c x t s z τ r.1
  let (tree, top) ← A.copied c x r s
  let commitment ← P.commitment sealed
  let moves ← moves
  let head := a.1 ++ sealed ++ top
  pure (if y.2 then some ((head, moves), released P commitment tree head y.1) else none)
theorem thin_eq (c x t r s z τ sealed) : A.thin c x t r s z τ sealed = thinWith A c x t r s z τ sealed (steps τ (A.part c).anchor.1 (A.part c).sealName (A.attempts c x t r s z false).2 0 []) := rfl
theorem thinWith_at (c x t r s z τ sealed d h) : (thinWith A c x t r s z τ sealed d).evaluate h = let u := (A.copied c x r s).evaluate h; let head := (A.tries c x t r.1 s (digestBytes z) false).1 ++ sealed ++ u.2; let y := A.result c x t s z τ r.1
    if y.2 then some ((head, d.evaluate h), released (A.part c) (((A.part c).commitment sealed).evaluate h) u.1 head y.1) else none := by simp only [thinWith, evaluate_bind, evaluate_pure]; rfl
include good in
theorem few_thinWith (c x t r s z τ sealed) {d} (k : Few d once Any) : Few (thinWith A c x t r s z τ sealed d) (2 * once + 2) Any :=
  step (Life.few_copied good ..) (fun _ _ => step (few_commitment _ (good.plain.2.2.2 c).1.2.2.1 _) (fun _ _ => step k (fun _ _ => done trivial) (by omega)) (by omega)) (by omega)
include r in
theorem copied_eq (c x a b b' σ σ' s) (same : ∀ i, half c σ (1, i) = half c σ' (1, i)) : A.copied c x (g a b, σ) s = A.copied c x (g a b', σ') s := by
  simp only [Life.copied, (r.keeps a).2, same]
include good in
/-- The draws of all tries: first those without the salts of the further tries. -/
theorem own_law (h) : (each fun _ : Fin (m + 1) => A.honest.sample).run h = (((many F υ g few).honest.sample.bind fun o => (each fun _ : Fin m => withSalts (.done ()) A.trees A.leaves 32).bind fun σ =>
    .done fun i => (o.1 i, Fin.cases o.2 (σ · |>.2) i))).run h := by
  have law {α : Type} {p : RA α} (k : p.QueryBound 0) : (withSalts p A.trees A.leaves 32).run h = (p.run h).bind fun a => (saltLaw A.trees A.leaves 32).map (a, ·) := by
    rw [run_quiet h (fun _ _ => false) _ (withSalts_noQuery k ..), run_quiet h (fun _ _ => false) _ k]; exact drawn_withSalts ..
  let S := withSalts (.done ()) A.trees A.leaves 32
  have one : A.honest.sample.run h = ((A.bare.sample.bind fun a => S.bind fun b => .done (a, b)).run h).map fun y => (y.1, y.2.2) := (law good.small.draws.1).trans (by
    simp only [S, Ride.run_bind, law (p := .done ()) trivial, RandomizedOracleAlgorithm.run, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def])
  rw [each_map (h := h) (f := fun _ => A.bare.sample.bind fun a => S.bind fun b => .done (a, b)) (fun _ y => (y.1, y.2.2)) fun _ => one, each_pair, Ride.run_bind]
  erw [law (qb_each (c := 0) fun _ => good.small.draws.1)]
  simp only [run_each (f := fun _ => S), S, Ride.run_bind, law (p := .done ()) trivial, RandomizedOracleAlgorithm.run, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  exact congrArg _ (funext fun o => congrArg _ (funext fun σ => congrArg _ (funext fun σ' => congrArg _ (funext (Fin.cases rfl fun _ => rfl)))))
def side (c : Bool) : Fin 2 := bif c then 1 else 0
/-- Both proofs of a try, from one table of salts or from two. -/
theorem fresh_law {α : Type} (τ : Bool → Tosses) (a b : Bool → ℕ) (s : Bool → Strategy ℕ α) (h) : (each fun j : Fin 2 => fresh A.trees A.leaves (τ (j != 0)) (a (j != 0)) (b (j != 0)) (s (j != 0))).run h =
    ((withSalts (.done ()) A.trees A.leaves 32).run h).map fun σ j => (steps (τ (j != 0)) (a (j != 0)) (b (j != 0)) ((s (j != 0)).salted (half (j != 0) σ.2 ⟨2, ·⟩)) 0 []).evaluate h := by
  have law n : (withSalts (.done ()) A.trees A.leaves n).run h = (saltLaw A.trees A.leaves n).map ((), ·) := (run_quiet h (fun _ _ => false) _ (withSalts_noQuery (by trivial) ..)).trans ((drawn_withSalts ..).trans (PMF.pure_bind ..))
  have k := congrArg (PMF.map fun y : (ℕ × ℕ → Bytes) × (ℕ × ℕ → Bytes) => fun j : Fin 2 => (steps (τ (j != 0)) (a (j != 0)) (b (j != 0)) ((s (j != 0)).salted (bif j != 0 then y.2 else y.1)) 0 []).evaluate h) (halves A.trees A.leaves)
  simp only [run_each, fresh, Ride.run_bind, run_step, law, PMF.map_bind, PMF.map_comp, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] at k ⊢
  refine Eq.trans ?_ (k.symm.trans (congrArg (PMF.map · _) (funext₂ fun σ j => by fin_cases j <;> rfl)))
  refine congrArg _ (funext fun u => congrArg _ (funext fun v => ?_))
  simp only [each, RandomizedOracleAlgorithm.run, PMF.pure_map]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)
end FlashProve.Compiler.Again.Hop
