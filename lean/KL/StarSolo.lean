-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StarSolo.lean: a root may be made of blank secrets, and a bond's moves of other data. -/
import KL.StarAlone
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star
open VerifiableInference Ride Counted
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
def mixed (a b : Salts) : Salts := fun i => if i.1 < 2 then b i else a i
theorem mixed_table {length} : ∀ l, ((tableOver length l).bind fun a => (tableOver length l).map (mixed a)) = tableOver length l
  | [] => by
    rw [tableOver, PMF.pure_bind, PMF.pure_map]
    exact congrArg _ (funext fun _ => ite_self _)
  | i :: l => by
    have up (a b : Salts) (x y) : mixed (Function.update a i x) (Function.update b i y) = Function.update (mixed a b) i (if i.1 < 2 then y else x) := funext fun j => by
      by_cases e : j = i
      · subst e; simp [mixed]
      · simp only [mixed, Function.update_of_ne e]
    rw [tableOver]
    conv_rhs => rw [← mixed_table l]
    simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind, up]
    refine congrArg _ (funext fun a => (PMF.bind_comm _ _ _).trans (congrArg _ (funext fun b => ?_)))
    by_cases e : i.1 < 2 <;> simp only [e, if_true, if_false, PMF.bind_const]
/-- The form of the openings. -/
def hollows (l : List (TreeShape × List ℕ)) : List Step := l.map fun x => .root (List.replicate (openingLength x.1 x.2) 0)
theorem lookup_zip {A B : Type} [BEq A] [LawfulBEq A] [DecidableEq A] (f : A → B) (a : A) : ∀ l : List A, (l.zip (l.map f)).lookup a = if a ∈ l then some (f a) else none
  | [] => rfl
  | x :: l => by
    rw [List.map_cons, List.zip_cons_cons, List.lookup_cons, lookup_zip f a l]
    by_cases e : a = x
    · simp [e]
    · simp [e, beq_false_of_ne e]
theorem release_tree {N A : Type} [DecidableEq N] (h) (part : Committed N A) (one : part.copies = 1) (s prover) :
    ((part.release s prover).evaluate h).trees 1 = [(part.copy.1, (part.copy.2.build (prover.copy s 1)).evaluate h)] := by
  simp only [Committed.release, one, List.range_one, List.mapM_cons, List.mapM_nil, evaluate_bind, evaluate_pure]; rfl
theorem code_shown {α A : Type} [Countable α] (x : α) (l : List A) (f : A → Bytes) (g : A → TreeShape × List ℕ) (e : ∀ a ∈ l, (f a).length = openingLength (g a).1 (g a).2) :
    code (x, l.map fun a => .root (f a)) = spelt (x, hollows (l.map g)) ++ l.flatMap f := by
  simp only [code, hollows, List.map_map, List.flatMap_map, Function.comp_def, Step.bytes, Step.blank, hollow]
  rw [List.map_congr_left fun a m => by rw [e a m]]
def rootError (abort : ℝ≥0∞) (sizes : ProverSizes) (q : ℕ) : ℝ≥0∞ := 2 * hidingError ⟨0, 1, 0, abort, 0⟩ ⟨0, sizes.states + 1, sizes.oracles, 1, sizes.start, 2⟩ 1 1 (q + 2)
def swapError (guess : ℝ≥0∞) (moves asks q : ℕ) : ℝ≥0∞ := 2 * hidingError ⟨0, 1, 0, 0, guess⟩ ⟨0, 2 * moves + 4, moves, 1, 16, asks + 2⟩ 1 1 q
theorem root_hop {K : Stock} {room abort sizes} (good : K.Good room abort sizes) (y) {lists : List (List ℕ)} (inner : ∀ place ∈ lists.flatten, place < K.part.copy.2.leaves) (few : lists.flatten.toFinset.card ≤ room) (q) :
    Under q (rootError abort sizes q) (fun _ : Unit => K.shown y lists) fun _ => K.shown K.blank lists := by
  let m (a : Bytes × Bytes) := spelt (a, hollows (lists.map (K.part.copy.2, ·)))
  let F : Solo K := ⟨K.Root, Unit, Unit, id, K.blank, (), .done (), fun _ _ _ a => telling (m a) (showing (lists.map (K.part.copy.1, ·)))⟩
  have play x a τ leaves t : F.play () x a τ leaves t = ⟨.message (m a) :: .answer [] [] false [] :: lists.map fun l => .answer [K.part.copy.1] l false [l.map fun p => (leaves p).2], ((), true), []⟩ :=
    (showing_play ..).trans (by simp [Function.comp_def])
  have fine : F.Fine lists.flatten.toFinset 0 ⟨sizes.moves + (lists.length + 2), sizes.states + 1, sizes.oracles, 1, sizes.start, 2⟩ :=
    { tape := trivial
      form _ x t := ⟨[], ⟨Nat.zero_le _, nofun⟩, fun a => by
        obtain ⟨-, b, c, d, e⟩ := showing_facts [K.part.copy] (lists.map (K.part.copy.1, ·))
        refine ⟨b, ⟨nofun, ?_⟩, c, few_telling fun t u v w => Counted.mono (e t u v w) (fun _ _ => trivial) le_rfl, fun τ leaves => ?_⟩
        · simp only [ite_self, Bool.false_eq_true, if_false]
          exact d (List.forall_mem_map.2 fun l u => ⟨_, List.lookup_cons_self, fun p v => inner p (List.mem_flatten.2 ⟨l, u, v⟩)⟩)
        rw [play]
        have := states_answers (fun l => ([K.part.copy.1], l, [l.map fun p => (leaves p).2])) lists
        exact ⟨by simp, by simp only [states, this]; exact (Bool.toNat_le _).trans (Nat.le_add_left ..), Nat.zero_le _⟩⟩
      online _ a table := PMF.pure (.message (m a) :: .answer [] [] false [] :: lists.map fun l => .answer [K.part.copy.1] l false [l.map table])
      hides _ x a τ leaves table same := by
        refine ⟨(PMF.pure_map ..).trans ?_, KL.unguessable_none fun _ _ => by rw [play]; rfl⟩
        rw [play]; dsimp only
        congr 3
        exact List.map_congr_left fun l u => congrArg (Move.answer _ _ _ [·]) (List.map_congr_left fun p v => have w := List.mem_flatten.2 ⟨l, u, v⟩; (same p (List.mem_toFinset.2 w) (inner p w)).symm) }
  let f (z : Posted × Bytes) : RA (Posted × Side) := (statementOf K.part.indexLength z.1.1 z.1.2.1 z.1.2.2).asExperimentStep.bind fun s =>
    let r := (decode z.2).getD (([], []), []); .done (z.1, ⟨s, r.1, [], fun l => ((lists.zip r.2).lookup l).elim [] Step.bytes⟩)
  have same y h : (K.shown y lists).run h = ((F.one y ()).bind f).run h := by
    rw [Ride.run_bind, Solo.one_run good fine y () h (fun d _ => let a := ((K.release y d).evaluate h).2; code (a.data, lists.map fun l => .root (a.tree.opening l))) fun d o long _ t => ?_]
    · simp only [Stock.shown, Stock.make, f, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def, PMF.bind_const, decode_code, Option.getD_some, lookup_zip,
        run_quiet h (fun _ _ => false) _ (withSalts_noQuery good.draw ..)]
      refine congrArg _ (funext fun d => congrArg PMF.pure (Prod.ext rfl ?_))
      simp only [Side.cut, Stock.release, sideOf, evaluate_bind, evaluate_pure, (release_one h K.part.salted good.plain.2.2.2 ..).1]
      congr 2
      funext l; split <;> rfl
    · rw [code_shown _ _ _ (K.part.copy.2, ·) fun l u => ?_]
      · simp only [F, telling, Strategy.salted, Strategy.run, showing_salted, evaluate_bind, showing_run, List.flatMap_map, List.lookup_cons_self, Option.elim]
        simp [m]
      simp only [Stock.release, sideOf, evaluate_bind, evaluate_pure, release_tree h K.part.salted good.plain.2.2.2, List.head?_cons, Option.map_some, Option.getD_some]
      exact opening_length h _ _ _ fun p v => ⟨long _, (good.small y d.1 ⟨default, default, default⟩).2.2.2.1.2.2.2.2.2 p (inner p (List.mem_flatten.2 ⟨l, u, v⟩))⟩
  intro W V
  exact Under.through (c := 2) (Solo.under good fine few ⟨Nat.le_add_right .., Nat.le_add_right .., le_rfl, le_rfl, le_rfl, one_le_two⟩ y K.blank (q + 2)) f
    (fun _ => qb_done (FewAlg.queryBound (few_statement ..)) _) (fun _ => same y) fun _ => same _
variable {B : Bond} {guess moves asks} (good : B.Good guess moves asks)
include good
theorem few_inner (τ s side D o) : Few (B.inner τ s side D o) asks Any := by
  have := few_salted (good.neat.choose_spec.2 D o.1 s (side false).data (side true).data).asks (o.2 ⟨2, ·⟩) ⟨[], 0, []⟩ [] []
  refine step ((few_along τ _ _ _ 0 asks ⟨[], 0, []⟩ [] [] ?_).1 []) (fun _ _ => done trivial) le_rfl
  rw [Strategy.run_eq_walk]; exact step this (fun _ _ => done trivial) le_rfl
omit good in
variable (B) in
/-- A commitment to nothing. -/
def toy : Stock := let shape : TreeShape := ⟨1, 0, .salted 0 false, false⟩
  ⟨B.Name, Unit, Unit, Unit, ⟨[], [], [], "", ((B.copy false).1, shape), ((B.copy false).1, shape), 1, 0, 0, Unit, fun _ _ _ _ => ([], []), "", [], (B.copy true).1, 0, 0, fun _ _ _ _ => ([], []), fun _ _ => .reject, fun _ _ _ => true⟩,
    .done (), B.trees, B.leaves, fun _ _ => ⟨(), (), fun _ _ _ => ([], []), fun _ _ _ _ => ([0, 0], .done (([], fun _ => []), true))⟩, ()⟩
def toyGood : (toy B).Good 0 0 ⟨0, 0, 0, 1, 16, 0⟩ :=
  have few y d σ : Few ((toy B).part.salted.release [] (((toy B).committer y d).salted σ)) 16 fun a => Few (a.statement 1) 2 Any := by
    have c {n r} : ¬TreeShape.InFours ⟨1, n, r, false⟩ := fun c => Bool.false_ne_true c.1
    simp only [Committed.release, toy, TreeShape.build, Committed.sealShape, c, List.range_one, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, if_false, levels_one]
    repeat refine ⟨by decide, fun _ => ?_⟩
    trivial
  { draw := trivial
    plain := ⟨nofun, nofun, rfl, rfl⟩
    table := ⟨good.copies.2.2.1, good.copies.2.2.2, Nat.le_of_succ_le good.copies.2.2.2, Nat.le_of_succ_le good.copies.2.2.2⟩
    small _ _ c := ⟨⟨rfl, trivial, fun _ => ⟨le_rfl, le_rfl, le_rfl⟩⟩, ⟨nofun, Nat.one_pos, trivial, Nat.one_le_two_pow, nofun, fun _ _ => rfl⟩,
      ⟨nofun, Nat.one_pos, trivial, Nat.one_le_two_pow, nofun, fun _ _ => show (digestBytes c.root ++ digestBytes c.point ++ []).length = 64 by simp [length_digestBytes]⟩,
      ⟨nofun, Nat.one_pos, trivial, Nat.one_le_two_pow, nofun, fun _ _ => rfl⟩, [], ⟨Nat.zero_le _, nofun⟩, trivial⟩
    even _ _ _ _ _ := trivial
    asks y d σ := ⟨Counted.mono (few y d σ) (fun _ _ => trivial) le_rfl, step (few y d σ) (fun _ k => step (a := 2) (P := Any) (step k (fun _ _ => done trivial) le_rfl) (fun _ _ => done trivial) le_rfl) (by decide)⟩
    offline c := PMF.pure ((((toy B).committer () ()).held [] c).offline c.tosses)
    hides _ c _ _ := dominated_on _ (v := fun _ => (((toy B).committer () ()).held [] c).offline c.tosses) ((PMF.map_const ..).subst (dominated_self _ _)) fun _ _ _ => ⟨trivial, rfl⟩
    salted _ _ _ _ := rfl
    drops _ _ := le_of_eq (ENNReal.tsum_eq_zero.2 fun _ => mul_eq_zero_of_right _ (if_pos rfl)) }
theorem swap (τ q) : Under q (swapError guess moves asks q) (B.thin τ false) (B.thin τ true) := by
  obtain ⟨shapes, fit, neat⟩ := good.neat
  let a := (B.copy false).1; let b := (B.copy true).1
  let D (z : B.Two) (x : Bool) := bif x then z.2.2.2.1 else z.2.2.1
  let u (z : B.Two) (x : Bool) : Equiv.Perm B.Tape := bif x then z.2.2.2.2 else 1
  let s z x t := (B.attempts (D z x) (u z x t) z.1 (z.2.1 false).data (z.2.1 true).data false).2
  let m (v : Bytes × List (Move B.Name) × Bytes × Bytes × Bytes) := spelt ((v.1, v.2.2), skeleton a b v.2.1 [])
  let v z x t := B.view τ z.1 z.2.1 (D z x) (u z x t)
  let F : Solo (toy B) := ⟨Bool, B.Two, B.Tape, fun _ => (), false, ([], fun _ => ⟨[], default, default⟩, Classical.arbitrary _, Classical.arbitrary _, 1), CodeToy.uniform _,
    fun z x t _ => if B.Agree τ z t then telling (m (v z x t)) (along τ a b (s z x t) 0) else .done ((), true)⟩
  have facts z x t := along_facts (τ := τ) (a := a) (b := b) ((B.copy false).2, fun p => ([], B.word (D z x) z.1 false p)) ((B.copy true).2, fun p => ([], B.word (D z x) z.1 true p)) (s z x t) [] [] 0 (neat ..).regular nofun
  simp only [List.nil_append, exists_eq_left'] at facts
  let g (v : Bytes × List (Move B.Name) × Bytes × Bytes × Bytes) : List (Move B.Name) := [.message (m v), .answer [] [] false []] ++ v.2.1.flatMap (ownMove a b)
  have play z x d τ' leaves t : F.play z x d τ' leaves t = if B.Agree τ z t then ⟨g (v z x t), ((), true), (B.play τ z.1 z.2.1 (D z x) (u z x t)).sent⟩ else ⟨[], ((), true), []⟩ := by
    simp only [Solo.play, F]; split
    exacts [(facts z x t).2.1 .., rfl]
  have agree {z t} (k : B.Agree τ z t) (x) : B.Kept τ z.1 z.2.1 (D z x) (u z x t) ∧ v z x t = v z false t := by cases x; exacts [⟨k.1, rfl⟩, ⟨k.2.1, k.2.2.symm⟩]
  have fine : F.Fine ∅ guess ⟨moves + 2, 2 * moves + 4, moves, 1, 16, asks + 2⟩ :=
    { tape _ := trivial
      form z x t := ⟨shapes, fit, fun d => by
        have short : (v z x t).2.1.length ≤ moves ∧ _ := (neat (D z x) (u z x t) z.1 _ _).short τ _
        have less (l : List (Move B.Name)) : (l.flatMap (ownMove a b)).length ≤ l.length := by
          induction l with
          | nil => rfl
          | cons y _ ih => cases y <;> simp only [List.flatMap_cons, ownMove, List.length_append, List.length_cons, List.length_nil] <;> omega
        have len : (g (v z x t)).length ≤ moves + 2 := Nat.add_le_add_right ((less _).trans short.1) 2
        refine and_assoc.1 (and_assoc.1 (and_assoc.1 ⟨?_, fun τ' leaves => ?_⟩))
        · simp only [F]; split
          swap; · exact ⟨⟨⟨trivial, trivial⟩, if_pos rfl⟩, fun _ _ _ => done trivial⟩
          refine ⟨⟨⟨(along_form τ a b _ 0 _).2 (neat ..).sends, nofun, ?_⟩, (along_form τ a b _ 0 []).1⟩, few_telling (few_along τ a b _ 0 asks ⟨[], 0, []⟩ [] [] ((neat ..).asks ..)).2⟩
          simp only [ite_self, Bool.false_eq_true, if_false]
          exact (facts z x t).2.2.1 _
        rw [play]; split
        exacts [⟨len, (KL.states_le ..).trans (Nat.mul_le_mul_left 2 len), short.2⟩, ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩]⟩
      online z _ _ := (lawOf F.tape).map fun t => if B.Agree τ z t then g (v z false t) else []
      hides z x d τ' leaves _ _ := by
        refine ⟨congrArg (PMF.map · _) (funext fun t => ?_), ?_⟩
        · rw [play]; split; exacts [congrArg g (agree ‹_› x).2, rfl]
        have k := (good.hides τ z.1 z.2.1 (D z x)).2
        have le {E : Set B.Tape} {E'} (e : ∀ t ∈ E', B.Agree τ z t → u z x t ∈ E) (e' : ∀ t ∈ E', ∃ p, (F.play z x d τ' leaves t).part p ≠ none) : eventProbability (lawOf F.tape) E' ≤ eventProbability (PMF.uniformOfFintype _) E := by
          rw [show lawOf F.tape = _ from KL.law_uniform B.Tape, event_eq _ E, ← expect_equiv (u z x), event_eq]
          refine Prob.expect_mono _ fun t => ?_
          by_cases c : t ∈ E'
          · obtain ⟨p, n⟩ := e' t c
            rw [Set.indicator_of_mem c, Set.indicator_of_mem (e t c (by_contra fun y => n (by rw [play, if_neg y]; rfl)))]; rfl
          · rw [Set.indicator_of_notMem c]; exact zero_le
        refine ⟨fun p y => (le (fun t c w => ?_) fun t c => ⟨p, c.2.trans_ne nofun⟩).trans (k.new p y), fun p p' ne => (le (fun t c w => ?_) fun t c => ⟨p, c.2.1⟩).trans (k.apart p p' ne),
          fun p y => (le (fun t c w => ?_) fun t c => ⟨p, c.2.2.trans_ne nofun⟩).trans (k.shut p (y ∘ g))⟩ <;> rw [Set.mem_ofPred_eq, (play z x d τ' leaves t).trans (if_pos w)] at c <;> refine ⟨(agree w x).1, ?_⟩
        · exact c.2
        · exact c.2
        refine ⟨fun y => c.2.1 (y.imp fun o y => ⟨y.1, ?_⟩), c.2.2⟩
        obtain ⟨e, mem⟩ := y
        obtain ⟨names, places, marked, found, i, n, j⟩ := Iop.Proof.mem_opened.1 mem
        exact Iop.Proof.mem_opened.2 ⟨_, places, false, _, List.mem_append_right _ (List.mem_flatMap.2 ⟨_, i, .head _⟩), List.mem_filter.2 ⟨n, decide_eq_true ((facts z x t).1 o (List.mem_of_getElem? e))⟩, j⟩ }
  let f (y : Posted × Bytes) : RA (Option Inner) := (withSalts (.done ()) B.trees B.leaves 40).bind fun σ => .done ((decode (α := Bytes × Bytes × Bytes × Bytes) y.2).map fun w =>
    (w.1.1, ⟨[], [], σ.2 (0, 0, 0), w.1.2.1, σ.2 (0, 0, 1), w.1.2.2.1, σ.2 (1, 0, 0), w.1.2.2.2, σ.2 (1, 0, 1)⟩, w.2))
  have quiet : (withSalts (.done ()) B.trees B.leaves 40).QueryBound 0 := withSalts_noQuery (by trivial) ..
  have same x z h : (B.thin τ x z).run h = ((F.one x z).bind f).run h := by
    rw [Ride.run_bind, Solo.one_run (toyGood good) fine x z h (fun _ o => if B.Agree τ z o.1 then code (((v z x o.1).1, (v z x o.1).2.2), (steps τ a b ((s z x o.1).salted (o.2 ⟨2, ·⟩)) 0 []).evaluate h) else []) fun d o _ long t => ?_]
    · have law {A : Type} {p : RA A} (k : p.QueryBound 0) : (withSalts p B.trees B.leaves 40).run h = _ := (run_quiet h _ _ (withSalts_noQuery k ..)).trans (drawn_withSalts ..)
      simp only [Bond.thin, f, Ride.run_bind, PMF.bind_const, Bond.own, PMF.bind_bind, PMF.bind_map, Function.comp_def]
      rw [law (p := CodeToy.uniform B.Tape) fun _ => trivial, law (p := .done ()) trivial, drawn_withSalts]
      conv_lhs => rw [saltLaw, ← mixed_table, ← saltLaw]
      simp only [lawOf, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, PMF.pure_bind, Function.comp_def]
      refine congrArg _ (funext fun t => congrArg _ (funext fun σ => congrArg _ (funext fun σ' => ?_)))
      split
      · rw [decode_code, run_map, run_step, PMF.pure_map]
        cases x <;> simp only [cond, Bond.inner, evaluate_bind, evaluate_pure] <;> rfl
      · rw [decode_nil]; rfl
    · simp only [F]; split; swap; · rfl
      obtain ⟨e, e'⟩ := (facts z x o.1).2.2.2 h _ [] long .nil
      simp only [telling, Strategy.salted, Strategy.run, evaluate_bind]
      refine (e' ..).trans ?_
      simp only [code, List.filterMap_nil, List.flatMap_nil, List.append_nil, List.nil_append]
      erw [e]; rfl
  intro W V
  exact Under.through (c := 0) (Solo.under (toyGood good) fine le_rfl ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, le_rfl, Nat.le_add_left 1 _⟩ false true q) f (fun _ => qb_done quiet _) (same false) (same true)
end FlashProve.Compiler.Star
