-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Goals.HeldProofs
import Proofs.Held.Retold
import Proofs.Held.Worlds
import Proofs.Keys.Top

/-! Draws that are made ahead have the law of fresh ones. After KL/AgainHeld. -/

noncomputable section
namespace Proofs.Held
open Statements Proofs.Keys
open scoped ENNReal Classical
local notation "RA" => RandomizedAlgorithm
variable {I : Interface} {A B α β : Type} {h : Hash}

theorem draws_map (f : α → β) : ∀ a : RA α, (a >>= fun x => pure (f x)).withDraws = a.withDraws >>= fun y => pure (f y.1, y.2)
  | .done _ => rfl
  | .query _ k => congrArg _ (funext fun x => draws_map f (k x))
  | .sample b k => congrArg (RandomizedAlgorithm.sample b) (funext fun x => by
      show (k x >>= fun x => pure (f x)).withDraws >>= _ = ((k x).withDraws >>= _) >>= _
      rw [draws_map f (k x)]; simp only [bind_assoc, pure_bind])
theorem draws_law : ∀ a : RA α, (a.withDraws.run h).map (·.1) = a.run h
  | .done _ => PMF.pure_map ..
  | .query _ k => draws_law (k _)
  | .sample _ k => (PMF.map_bind ..).trans (congrArg _ (funext fun d => by
      rw [← draws_law (k d), RandomizedAlgorithm.run_bind, PMF.map_bind]; simp only [RandomizedAlgorithm.run_pure, PMF.pure_map]; rfl))
theorem draws_again : ∀ (a : RA α), ∀ y ∈ (a.withDraws.run h).support, (a.withCoins (y.2.getD · 0)).evaluate h = y.1
  | .done _, _, m => by cases (PMF.mem_support_pure_iff ..).1 m; rfl
  | .query _ k, y, m => draws_again (k _) y m
  | .sample _ k, y, m => by
    obtain ⟨d, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    rw [RandomizedAlgorithm.run_bind] at m; obtain ⟨z, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    cases (PMF.mem_support_pure_iff ..).1 m
    simp only [RandomizedAlgorithm.withCoins, List.getD_cons_zero, List.getD_cons_succ, Fin.ofNat_val_eq_self]
    exact draws_again (k d) z u
theorem bound_draws : ∀ (a : RA α) n, a.QueryBound n → a.withDraws.QueryBound n
  | .done _, _, _ => bound_pure ..
  | .query _ _, 0, u => u.elim
  | .query _ k, n + 1, u => fun x => bound_draws (k x) n (u x)
  | .sample _ k, n, u => bound_sample.2 fun x => bound_before (bound_draws (k x) n (bound_sample.1 u x)) fun _ => bound_pure ..
theorem bound_coins : ∀ (a : RA α) n c, a.QueryBound n → (a.withCoins c).toRandomized.QueryBound n
  | .done _, _, _, _ => bound_pure ..
  | .query _ _, 0, _, u => u.elim
  | .query _ k, n + 1, c, u => fun x => bound_coins (k x) n c (u x)
  | .sample _ k, n, c, u => bound_coins (k _) n _ (bound_sample.1 u _)

variable {S : Service I}
variable (S) in
abbrev Job : Type := S.State × I.Mode × List ClientRequest
variable (S) in
abbrev Made : Type := Job S × (I.BatchString × (ℕ → I.Package)) × List ℕ
theorem strings_eq (s m l) : S.strings (s, m, l) = S.batch s m l >>= fun x => pure (x.1, x.2.1) := rfl
variable (h)
def dress (j : Job S) : PMF (Made S) := ((S.strings j).withDraws.run h).map (j, ·)
def dressed : List (Job S) → PMF (List (Made S))
  | [] => PMF.pure []
  | j :: rest => (dress h j).bind fun y => (dressed rest).map (y :: ·)
variable {h}
theorem dressed_more (j : Job S) : ∀ l, dressed h (l ++ [j]) = (dressed h l).bind fun L => (dress h j).map (L ++ [·])
  | [] => by simp only [List.nil_append, dressed, PMF.pure_bind, PMF.pure_map]; rfl
  | i :: l => by simp only [List.cons_append, dressed, dressed_more j l, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
theorem pick {γ} : ∀ (l : List (Job S)) (i : ℕ) (k : Option (Made S) → List (Made S) → PMF γ), (dressed h l).bind (fun L => k L[i]? (L.eraseIdx i)) = (l[i]?.elim (PMF.pure none) fun j => (dress h j).map some).bind fun o => (dressed h (l.eraseIdx i)).bind (k o)
  | [], _, _ => by simp [dressed]
  | j :: l, 0, _ => by simp [dressed, PMF.bind_map, Function.comp_def]
  | j :: l, i + 1, k => by
    simp only [dressed, PMF.bind_bind, PMF.bind_map, Function.comp_def, List.getElem?_cons_succ, List.eraseIdx_cons_succ, fun y => pick l i fun o L => k o (y :: L)]
    exact PMF.bind_comm ..
theorem mem_dressed : ∀ (l : List (Job S)), ∀ L ∈ (dressed h l).support, L.map (·.1) = l ∧ ∀ y ∈ L, y ∈ (dress h y.1).support
  | [], _, m => by cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨rfl, nofun⟩
  | j :: l, _, m => by
    obtain ⟨y, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨L, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
    exact ⟨congrArg _ (mem_dressed l L v).1, List.forall_mem_cons.2 ⟨u, (mem_dressed l L v).2⟩⟩
variable {work : ℕ → HoldingState S → List ClientRequest → RA Unit}
theorem real (most sched D n) : (worldAt (S.holding most work) h).experiment sched D n = (upon most (worldAt S h)).experiment sched D n := by
  have k (x : Commitment × I.Published × S.State) d := mixed (V := worldAt (S.holding most work) h) (V' := upon most (worldAt S h)) (R := fun μ s => ∃ d l, μ = (dressed h l).map fun L => (⟨s.2, d, L, s.1⟩ : HoldingState S)) rfl ?_ sched (D x.1 x.2.1) n { commitment := x.1, published := x.2.1 } _ ([], x.2.2) ⟨d, [], rfl⟩
  · refine .trans ?_ (PMF.bind_map ..).symm
    show ((S.start.withDraws >>= _).run h).bind _ = (S.start.run h).bind _
    rw [RandomizedAlgorithm.run_bind, ← draws_law S.start, PMF.bind_map, PMF.bind_bind]
    exact congrArg _ (funext fun y => (PMF.pure_bind ..).trans (.trans (by erw [dressed, PMF.pure_map, PMF.pure_bind]) (k y.1 y.2)))
  rintro _ ⟨b, s⟩ ⟨d, l, rfl⟩
  refine ⟨fun x _ F G e => ?_, fun ⟨o, m⟩ _ F G e => ?_, fun t a _ F G e => ?_⟩ <;> replace e y b s l := (PMF.bind_map ..).symm.trans (e y _ (b, s) ⟨d, l, rfl⟩) <;>
    simp only [Service.holding, upon, shown, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, PMF.pure_map, Function.comp_def] at e ⊢
  · exact e ..
  swap
  · unfold leftAt; split <;> simp only [Option.elim, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, Function.comp_def]; swap; · exact e ..
    exact (PMF.bind_comm ..).trans (congrArg _ (funext fun _ => e ..))
  have none := quietly (γ := I.Package) ⟨o, m⟩
  cases o <;> simp only [passed, Sum.elim_inr, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_const, none, silent, Sum.isLeft_inl, Sum.isLeft_inr]
  · rename_i mode i
    split; swap
    · simp only [Sum.elim_inr, RandomizedAlgorithm.run_pure, PMF.pure_bind, none]; exact e ..
    simp only [Sum.elim_inl, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, lifted, List.map_map, Prod.map, id]
    by_cases stands : ∃ j ∈ l[i]?, S.strings j = S.strings (s, mode, m.map (·.1))
    · obtain ⟨j, at', same⟩ := stands
      let k (o : Option (Made S)) L := o.elim (G (silent true ⟨.lose 0, []⟩, b, s)) fun y =>
        F ((.release mode i, .inl y.2.1.1, (m.zipIdx.filter (·.1.2)).map fun x => (x.1.1, some (y.2.1.2 x.2))), ⟨(((S.batch s mode (m.map (·.1))).withCoins (y.2.2.getD · 0)).evaluate h).2.2, d, L, b ++ [true]⟩)
      refine (on (g := fun L => k L[i]? (L.eraseIdx i)) fun L u => ?_).trans ((pick l i k).trans ?_)
      · obtain ⟨y, v, w⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans ((mem_dressed l L u).1 ▸ at'))
        rw [v, Option.filter_some, if_pos (by rw [w]; exact decide_eq_true same)]
        simp only [k, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, DeterministicAlgorithm.run_toRandomized, PMF.bind_bind, PMF.pure_bind, Option.elim]; rfl
      rw [at', Option.elim, dress, same, strings_eq, draws_map (fun x : _ × _ × _ => (x.1, x.2.1)), RandomizedAlgorithm.run_bind, ← draws_law (S.batch ..)]
      simp only [PMF.bind_map, PMF.map_bind, PMF.bind_bind, RandomizedAlgorithm.run_pure, PMF.pure_map, PMF.pure_bind, Function.comp_def, k, Option.elim]
      exact on fun z u => by simp only [draws_again _ z u]; exact e ..
    refine (on fun L u => ?_).trans ((PMF.bind_comm ..).trans (congrArg _ (funext fun z => e _ _ _ l)))
    rw [Option.filter_eq_none_iff.2 fun y v w => stands ⟨y.1, by rw [← (mem_dressed l L u).1, List.getElem?_map, v]; rfl, of_decide_eq_true w⟩]
    simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.pure_bind]
  · rw [← e _ _ _ (l ++ [(s, _, m.map (·.1))]), dressed_more]; simp only [dress, PMF.bind_bind, PMF.bind_map, Function.comp_def]; rfl
  · rename_i i
    refine (on fun L u => ?_).trans (e _ _ _ l)
    cases v : L[i]? <;> simp only [Option.elim, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, DeterministicAlgorithm.run_toRandomized, PMF.bind_bind, PMF.pure_bind, none]
    obtain ⟨z, w, y⟩ := (PMF.mem_support_map_iff ..).1 ((mem_dressed l L u).2 _ (List.mem_of_getElem? v))
    rw [← y]; simp only [draws_again _ z w, decide_true]
  · rename_i i
    exact (pick l i fun _ L => F (_, ⟨s, d, L, b ++ [false]⟩)).trans ((congrArg _ (funext fun _ => e ..)).trans (PMF.bind_const ..))
  · exact e ..
variable {limits : Limits I.Mode} (turns : ℕ)
theorem named (h) : (∀ s b, ∀ y ∈ ((worldAt S h).batch s b).support, y.1.1 = b.mode) ∧ ∀ (X : ServiceSimulator I A B) leak n s b, ∀ y ∈ ((X.world leak n).batch s b).support, y.1.1 = b.mode :=
  ⟨fun _ _ _ m => by obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; rfl, fun _ _ _ _ _ _ m => by
    obtain ⟨_, -, u⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨_, -, v⟩ := (PMF.mem_support_bind_iff ..).1 u; cases (PMF.mem_support_pure_iff ..).1 v; rfl⟩
theorem holds {P} (k : HoldsInEveryRun S limits P) : HoldsInEveryRun (S.holding limits.batches work) (heldLimits limits turns) fun h view => P h (released view) ∧ AllAgree limits.batches view := fun run h z seen => by
  have e := experiment run (named (S := S) (A := Unit) (B := Unit) h).1
  rw [← real (work := work), ← run_experiment, ← run_experiment] at e
  obtain ⟨u, m, y⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ (PMF.mem_support_map_iff ..).2 ⟨z, seen, rfl⟩)
  obtain ⟨a, b⟩ := Prod.mk.inj (Prod.mk.inj y).2
  exact ⟨a ▸ k (below run) h _ m, b.mp trivial⟩
theorem hides {X : ServiceSimulator I A B} {leak e} (k : ZeroKnowledgeBy X S leak limits e) : ZeroKnowledgeBy (waiting limits.batches X) (S.holding limits.batches work) (leakAtRelease leak) (heldLimits limits turns) e := fun run => by
  obtain ⟨near, zero⟩ := k (below run)
  have at' {U} (f) (E) := (PMF.toOuterMeasure_map_apply _ _ E).symm.trans ((congrArg (·.toOuterMeasure E) (experiment run (U := U) f)).trans (PMF.toOuterMeasure_map_apply ..))
  have own := (named (S := S) fun _ _ => false).2 X leak limits.batches
  dsimp only; rw [ideal]
  refine ⟨iSup_le fun E => le_of_eq_of_le ?_ ((le_iSup _ (back (root run) ⁻¹' E)).trans near), (at' own {x | ¬x.2.1.trace.Consistent}).trans zero⟩
  rw [show PMF.toOuterMeasure _ E = PMF.toOuterMeasure _ (back (root run) ⁻¹' E) from at' own (Prod.fst ⁻¹' E), show Prob _ E = Prob _ (back (root run) ⁻¹' E) from MeasureTheory.lintegral_congr fun h => by
    rw [run_experiment, run_experiment, real]; exact at' (named (A := A) (B := B) h).1 (Prod.fst ⁻¹' E)]; rfl
theorem asks_iff {a b} : S.QueryBound a b ↔ Asks S a b := ⟨fun k => ⟨k.1, fun s => (k.2 s).1, fun s => (k.2 s).2⟩, fun k => ⟨k.1, fun s => ⟨k.2 s, k.3 s⟩⟩⟩
theorem asks {a b most} (k : Asks S a b) (few : ∀ w d l, (work w d l).QueryBound b) : Asks (S.holding most work) a b := by
  have files j : (S.strings j).QueryBound b := bound_before (k.batch ..) fun _ => bound_pure ..
  refine ⟨bound_before (bound_draws _ _ k.start) fun _ => bound_pure .., fun s o l => ?_, fun s i _ => ?_⟩ <;> dsimp only [Service.holding]; swap
  · split; exacts [bound_before (k.bitCheck ..) fun _ => bound_pure .., bound_pure ..]
  cases o <;> dsimp only
  · split; swap; · exact bound_pure ..
    split; exacts [bound_before (bound_coins _ _ _ (k.batch ..)) fun _ => bound_pure .., bound_before (k.batch ..) fun _ => bound_pure ..]
  · exact bound_before (bound_draws _ _ (files _)) fun _ => bound_pure ..
  · rename_i i; cases s.held[i]?; exacts [bound_pure .., bound_before (bound_coins _ _ _ (files _)) fun _ => bound_pure ..]
  · exact bound_pure ..
  · exact bound_before (few ..) fun _ => bound_pure ..

theorem released_eq (v : ServiceView I.withOrders) : released v = v.released := by
  simp only [released, ServiceView.released, leftAt]; congr 2; funext x; split <;> rfl

theorem price_turns {q t : ℕ} (many : 2 ^ 22 ≤ t) (few : q ≤ 2 ^ 72) : priceOf (q + t * (2 ^ 56 + 2) + 2 ^ 72 + 2) (17 * t) ≤ keyError t := by
  have : (q + t * (2 ^ 56 + 2) + 2 ^ 72 + 2 + 17 * t) * (17 * t) + 65 ≤ t ^ 2 * 2 ^ 61 := by
    have a : q + t * (2 ^ 56 + 2) + 2 ^ 72 + 2 + 17 * t ≤ t * (2 ^ 56 + 2 ^ 53) := by omega
    have b := Nat.mul_le_mul_right (17 * t) a
    have c : t * (2 ^ 56 + 2 ^ 53) * (17 * t) = t ^ 2 * (17 * (2 ^ 56 + 2 ^ 53)) := by ring
    have d : 1 ≤ t ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [c] at b; generalize t ^ 2 = u at *; omega
  rw [priceOf, keyError, ← ENNReal.mul_div_mul_right _ (2 ^ 195) (c := 2 ^ 61) (by simp) (by simp), ← pow_add]
  exact ENNReal.div_le_div_right (by exact_mod_cast this) _

end Proofs.Held

