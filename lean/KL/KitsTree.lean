-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KitsTree.lean: what a tree with fresh salts doesn't open may change. After KL/StarSolo. -/
import KL.KitsAsks
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits
open VerifiableInference Ride Counted Star
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
open Function
/-- A tree with fresh salts: its root, and openings at these lists only. -/
def shownTree (shape : TreeShape) (lists : List (List ℕ)) (word : ℕ → Bytes) : RA Tree := (drawList shape.leaves 32).bind fun a =>
  (shape.build fun place => (a place, word place)).asExperimentStep.bind fun tree => .done ⟨tree.root, fun l => if l ∈ lists then tree.opening l else []⟩
def treeError (once q : ℕ) : ℝ≥0∞ := 2 * hidingError ⟨0, 1, 0, 0, 0⟩ ⟨0, 4, 1, 1, 16, once + 4⟩ 1 1 q
theorem drawList_succ (n l) : lawOf (drawList (n + 1) l) = (lawOf (drawList n l)).bind fun a => (lawOf (drawBytes l)).map (update a n) := by
  have long {h} : ∀ (k : List ℕ) y, y ∈ ((k.mapM fun _ => drawBytes l).run h).support → y.length = k.length := fun k => by
    induction k with
    | nil => intro _ m; cases (PMF.mem_support_pure_iff ..).1 m; rfl
    | cons _ _ ih => intro _ m; rw [List.mapM_cons] at m; obtain ⟨_, -, u⟩ := mem_bind m; obtain ⟨_, v, rfl⟩ := mem_map_run u; exact congrArg (· + 1) (ih _ v)
  simp only [drawList, List.range_succ, List.mapM_append, List.mapM_cons, List.mapM_nil, lawOf, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  refine bind_on fun y m => congrArg _ (funext fun x => congrArg PMF.pure (funext fun i => ?_))
  obtain rfl : y.length = n := (long _ y m).trans List.length_range
  simp only [update_apply, List.getD_eq_getElem?_getD, List.getElem?_append]; split_ifs <;> simp_all; first | omega | (rw [List.getElem?_eq_none (by simp; omega)]; rfl)
/-- A row of the table, drawn anew. -/
theorem row_law {trees leaves first g t} (u : g < 8) (v : t < trees) (w : (if g = 0 then first else 32) = 32) : ∀ n ≤ leaves, saltLaw trees leaves first =
    (saltLaw trees leaves first).bind fun σ => (lawOf (drawList n 32)).map fun a i => if i.1 = g ∧ i.2.1 = t ∧ i.2.2 < n then a i.2.2 else σ i
  | 0, _ => (PMF.bind_pure _).symm.trans (congrArg _ (funext fun σ => Eq.symm ((PMF.pure_map ..).trans (congrArg _ (funext fun _ => if_neg (by omega))))))
  | n + 1, le => by
    conv_lhs => rw [saltLaw, tableOver_fresh (mem_indices u v le), ← saltLaw, row_law u v w n (by omega), w]
    simp only [drawList_succ, PMF.map, PMF.bind_bind, PMF.pure_bind, comp_def]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun ⟨a, b, c⟩ => ?_))))
    simp only [update_apply, Prod.mk.injEq]; split_ifs <;> first | rfl | omega
theorem build_congr (h) (shape : TreeShape) {a b : Leaves} (same : ∀ p < shape.leaves, a p = b p) : let x := (shape.build a).evaluate h; let y := (shape.build b).evaluate h
    x.root = y.root ∧ ∀ l : List ℕ, (∀ p ∈ l, p < shape.leaves) → x.opening l = y.opening l := by
  have e : ((List.range shape.leaves).mapM fun p => shape.rule.hash p (a p).1 (a p).2).evaluate h = ((List.range shape.leaves).mapM fun p => shape.rule.hash p (b p).1 (b p).2).evaluate h := by
    simp only [evaluate_mapM]; exact List.map_congr_left fun p m => by rw [same p (List.mem_range.1 m)]
  simp only [TreeShape.build, evaluate_bind, e]
  split <;> simp only [evaluate_bind, evaluate_pure, true_and] <;> exact fun l m => congrArg (· ++ _) (List.flatMap_congr fun p u => by rw [same p (m p u)])
/-- A commitment to nothing. -/
abbrev empty (leaves : ℕ) : Stock := let shape : TreeShape := ⟨1, 0, .salted 0 false, false⟩
  ⟨ℕ, Unit, Unit, Unit, ⟨[], [], [], "", (0, shape), (0, shape), 1, 0, 0, Unit, fun _ _ _ _ => ([], []), "", [], 1, 0, 0, fun _ _ _ _ => ([], []), fun _ _ => .reject, fun _ _ _ => true⟩,
    .done (), 2, leaves + 2, fun _ _ => ⟨(), (), fun _ _ _ => ([], []), fun _ _ _ _ => ([0, 0], .done (([], fun _ => []), true))⟩, ()⟩
def emptyGood (n : ℕ) : (empty n).Good 0 0 ⟨0, 0, 0, 1, 16, 0⟩ :=
  have few y d σ : Few ((empty n).part.salted.release [] (((empty n).committer y d).salted σ)) 16 fun a => Few (a.statement 1) 2 Any := by
    have c {n r} : ¬TreeShape.InFours ⟨1, n, r, false⟩ := fun c => Bool.false_ne_true c.1
    simp only [Committed.release, empty, TreeShape.build, Committed.sealShape, c, List.range_one, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, if_false, levels_one]
    repeat refine ⟨by decide, fun _ => ?_⟩
    trivial
  { draw := trivial
    plain := ⟨nofun, nofun, rfl, rfl⟩
    table := ⟨le_rfl, Nat.le_add_left .., Nat.le_add_left 1 _, Nat.le_add_left 1 _⟩
    small _ _ c := ⟨⟨rfl, trivial, fun _ => ⟨le_rfl, le_rfl, le_rfl⟩⟩, ⟨nofun, Nat.one_pos, trivial, Nat.one_le_two_pow, nofun, fun _ _ => rfl⟩,
      ⟨nofun, Nat.one_pos, trivial, Nat.one_le_two_pow, nofun, fun _ _ => show (digestBytes c.root ++ digestBytes c.point ++ []).length = 64 by simp [length_digestBytes]⟩,
      ⟨nofun, Nat.one_pos, trivial, Nat.one_le_two_pow, nofun, fun _ _ => rfl⟩, [], ⟨Nat.zero_le _, nofun⟩, trivial⟩
    even _ _ _ _ _ := trivial
    asks y d σ := ⟨Counted.mono (few y d σ) (fun _ _ => trivial) le_rfl, step (few y d σ) (fun _ k => step (a := 2) (P := Any) (step k (fun _ _ => done trivial) le_rfl) (fun _ _ => done trivial) le_rfl) (by decide)⟩
    offline c := PMF.pure ((((empty n).committer () ()).held [] c).offline c.tosses)
    hides _ c _ _ := dominated_on _ (v := fun _ => (((empty n).committer () ()).held [] c).offline c.tosses) ((PMF.map_const ..).subst (dominated_self _ _)) fun _ _ _ => ⟨trivial, rfl⟩
    salted _ _ _ _ := rfl
    drops _ _ := le_of_eq (ENNReal.tsum_eq_zero.2 fun _ => mul_eq_zero_of_right _ (if_pos rfl)) }
/-- What isn't opened may change. -/
theorem tree_hop {shape : TreeShape} {lists : List (List ℕ)} {once} (few : ∀ leaves, Few (shape.build leaves) once Any) (inner : ∀ place ∈ lists.flatten, place < shape.leaves) (q) :
    Under (Z := {w : (ℕ → Bytes) × (ℕ → Bytes) // (∀ u ∈ [w.1, w.2], Salted (0, shape, fun place => ([], u place))) ∧ ∀ place ∈ lists.flatten, w.1 place = w.2 place}) q (treeError once q)
      (fun w => shownTree shape lists w.1.1) fun w => shownTree shape lists w.1.2 := by
  intro W V pre z
  obtain ⟨w₀, -⟩ := (lawOf pre).support_nonempty
  let m := spelt ((), Step.root (List.replicate 32 0) :: hollows (lists.map (shape, ·)))
  let word (w : type_of% (z w₀)) (x : Bool) := bif x then w.1.2 else w.1.1
  let F : Solo (empty shape.leaves) := ⟨Bool, _, Unit, fun _ => (), false, z w₀, .done (), fun w x _ _ => telling m (.oracle (2 : ℕ) shape (fun p => ([], word w x p)) (showing (lists.map ((2 : ℕ), ·))))⟩
  have salted w x : Salted (0, shape, fun p => ([], word w x p)) := w.2.1 _ (by cases x <;> simp [word])
  have within l (u : l ∈ lists) p (v : p ∈ l) : p ∈ lists.flatten := List.mem_flatten.2 ⟨l, u, v⟩
  have shows τ g o : ∀ (l : List (List ℕ)) moves, (showing (l.map ((2 : ℕ), ·))).play τ g moves [(2, o)] = ⟨moves ++ l.map fun y => .answer [2] y false [y.map fun p => (o.2 p).2], ((), true), [(2, o)]⟩ := fun l => by
    induction l with
    | nil => simp [showing, Strategy.play]
    | cons _ _ ih => simp [showing, Strategy.play, ih]
  let g w : List (Move ℕ) := [.message m, .answer [] [] false [], .oracle 2 shape] ++ lists.map fun l => .answer [2] l false [l.map (word w false)]
  have play w x a τ leaves t : F.play w x a τ leaves t = ⟨g w, ((), true), [((2 : ℕ), shape, fun p => ([], word w x p))]⟩ := (shows ..).trans (congrArg (fun l => Play.mk (_ ++ l) _ _)
    (List.map_congr_left fun l u => congrArg (Move.answer _ _ _ [·]) (List.map_congr_left fun p v => by cases x; exacts [rfl, (w.2.2 p (within l u p v)).symm])))
  have fine : F.Fine ∅ 0 ⟨lists.length + 3, 4, 1, 1, 16, once + 4⟩ :=
    { tape := trivial
      form w x t := ⟨[shape], ⟨one_le_two, List.forall_mem_singleton.2 fun _ => Nat.le_add_right ..⟩, fun a => by
        obtain ⟨-, b, c, d, e⟩ := showing_facts [(2, shape), (empty shape.leaves).part.copy] (lists.map ((2 : ℕ), ·))
        refine ⟨⟨rfl, b⟩, ⟨nofun, rfl, (salted w x).2.2, d (List.forall_mem_map.2 fun l u => ⟨_, List.lookup_cons_self, fun p v => inner p (within l u p v)⟩)⟩, c,
          few_telling (q := once + 2) fun t u v e' => step (few _) (fun _ _ => step (few_absorb ..) (fun _ k => Counted.mono (e _ _ _ k) (fun _ _ => trivial) (Nat.zero_le _)) (by omega)) (by omega), fun τ leaves => ?_⟩
        rw [play]
        have := states_answers (fun l => ([2], l, [l.map (word w false)])) lists; dsimp only at this
        refine ⟨by simp [g], ?_, le_rfl⟩
        simp only [g, List.cons_append, List.nil_append, states, this]; have := Bool.toNat_le (false || m ≠ []); simp at this ⊢; omega⟩
      online w _ _ := PMF.pure (g w)
      hides w x a τ leaves _ _ := ⟨(PMF.pure_map ..).trans (by rw [play]), KL.unguessable_none fun _ ⟨i, y⟩ => by
        rw [play]; cases i; exacts [part_salted rfl (by exact (salted w x).1) y, rfl]⟩ }
  let f (y : Posted × Bytes) : RA Tree := let r := ((decode (α := Unit) y.2).getD ((), [])).2; .done ⟨(r.headD (.root [])).bytes, fun l => ((lists.zip r.tail).lookup l).elim [] Step.bytes⟩
  have same x w h : (shownTree shape lists (word w x)).run h = ((F.one x w).bind f).run h := by
    rw [shownTree, Ride.run_bind, Ride.run_bind h f, Solo.one_run (emptyGood _) fine x w h (fun _ o => let a := (shape.build fun p => (o.2 (2, 0, p), word w x p)).evaluate h; code ((), .root a.root :: lists.map fun l => .root (a.opening l))) fun d o _ long t => ?_]
    · rw [drawn_withSalts _ _ _ 40, row_law (g := 2) (t := 0) (first := 40) (by omega) two_pos rfl shape.leaves (Nat.le_add_right ..), run_quiet h (fun _ _ => false) _ (Twin2.drawList_quiet ..)]
      simp only [f, step_map, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, comp_def, decode_code, Option.getD_some, List.tail_cons, lookup_zip, List.headD_cons, Step.bytes, true_and]
      have k {α : Type} {μ : PMF α} {p : PMF Tree} {g : α → PMF Tree} (e : ∀ a, g a = p) : μ.bind g = p := (congrArg _ (funext e)).trans (PMF.bind_const ..)
      refine Eq.symm (k fun _ => k fun _ => k fun σ => congrArg _ (funext fun a => congrArg PMF.pure ?_))
      obtain ⟨u, v⟩ := build_congr h shape (a := fun p => (if p < shape.leaves then a p else σ (2, 0, p), word w x p)) (b := fun p => (a p, word w x p)) fun p lt => by rw [if_pos lt]
      refine congrArg₂ Tree.mk u (funext fun l => ?_)
      split; exacts [v l fun p k => inner p (within l ‹_› p k), rfl]
    simp only [F, telling, Strategy.salted, Strategy.run, showing_salted, evaluate_bind, showing_run, List.flatMap_map, List.lookup_cons_self, Option.elim, code, List.map_cons, List.map_map, List.flatMap_cons, comp_def, Step.bytes, Step.blank, hollow,
      TreeShape.length_root]
    rw [List.map_congr_left fun l u => by rw [opening_length h shape (fun p => (o.2 (2, 0, p), word w x p)) l fun p v => ⟨long _, (salted w x).2.2.2.2.2 p (inner p (within l u p v))⟩]]
    simp [m, hollows, comp_def]; rfl
  exact Under.through (c := 0) (Solo.under (emptyGood _) fine le_rfl ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, le_rfl, Nat.le_add_left 1 _⟩ false true q) f (fun _ => trivial) (same false) (same true) pre z
end FlashProve.Compiler.Kits
