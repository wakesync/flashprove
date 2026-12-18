-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedRootSolo.lean: roots, bonds and short threads under a table of given answers. The text follows KL/StarSolo, KL/StarLay and KL/AfterSpine. -/
import KL.AfterStar
import KL.AfterSpine
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star.At
open VerifiableInference Ride Counted
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
section
open Prob
variable {K γ : Type} {B : Finset K} {L : K → Digest} {h : Hash} {ok : BitString → Prop} {f : γ → ℝ≥0∞} {key : ℕ ⊕ ℕ × ℕ → K} {M Old Q} (g : Ahead B L h ok key M Old Q) {old : Entries}
  {X : Bond} {guess asks} (good : X.Good guess M asks) (D : X.Data) (o : X.Tape × Salts) (s : List Compiler.Bytes) (side : Bool → Side) (κ : List Compiler.Bytes → Keyed K γ)
local notation "σ" => fun j => L (key (Sum.inl j))
local notation "τ" => fun k i => L (key (Sum.inr (k, i)))
attribute [local irreducible] chainInput cellInput digestBytes low Star.At
include g good in
/-- Bond.low_keyed, which asks only of the first input that is laid. -/
theorem low_keyed (seals : Seals ok) (before : ∀ z ∈ old, Q z.1 ∧ ∀ j ≤ 2 * M, ¬ Star.At (L (key (.inl j))) z.1)
    {lists : Bool → List (List ℕ)} (wide : ∀ c, X.asked τ c ⊆ lists c) {y : List Compiler.Bytes × Entries} (new : ∀ a ∈ y.2, X.Begins a.1 → (Q a.1 ∧ ∀ j ≤ 2 * M, ¬ Star.At (L (key (.inl j))) a.1) ∧ ∀ z ∈ old, a.1 ≠ z.1) : let cut c := (side c).cut (lists c); X.Kept τ s cut D o.1 → (X.laid σ τ M cut ((X.inner τ s cut D o).evaluate h)).evaluate h = some y →
    (∀ z ∈ y.2 ++ old, Q z.1) ∧ low B L h ok f (κ y.1) (y.2 ++ old) (fun c => Old c ∨ ∃ z, c = key z) ≤ low B L h ok f (Bond.keyed key D o s side κ) old Old := by
  intro cut kept e
  obtain ⟨_, last, -⟩ := Bond.laid_later _ e
  replace new := new _ (last ▸ List.mem_append_right _ (.head _)) ⟨_, rfl⟩
  clear last
  obtain ⟨given, k, a, b, -⟩ := Bond.played good D o s side _ kept
  rw [Bond.laid] at e; split at e; · cases e
  simp only [Bond.inner, evaluate_bind, evaluate_pure, Option.map_eq_some_iff] at e new
  obtain ⟨y, e, rfl⟩ := e
  have neat := good.neat.choose_spec.2 D o.1 s (side false).data (side true).data
  have u κ := low_run (f := f) (old := old) (A := (side false).tree) (A' := (side true).tree) g κ _ [] [] [] ⟨0, 0, [], [_]⟩ [] _ 0 y 0 rfl (neat.even.salted _) (Strategy.regular_salted _ _ _ _ neat.regular) le_rfl a le_rfl
    (List.forall_mem_cons.2 ⟨⟨new.1.1, fun j u _ w => absurd w (new.1.2 j u)⟩, fun z m => ⟨(before z m).1, fun j u _ w => absurd w ((before z m).2 j u)⟩⟩)
    (fun _ _ _ _ m => ⟨fun n => if_pos (wide _ (b _ _ _ _ m false n)), fun n => if_pos (wide _ (b _ _ _ _ m true n))⟩) e
  refine ⟨(u fun _ => .done none).1, le_trans ?_ (low_step (fun z m => g.owns.1 _ (before z m).1) _ (g.lets.sealing seals _ _ _))⟩
  refine le_trans (le_trans (le_of_eq ?_) (u _).2) (low_mark (g.keys.2.2.1 0 (Nat.zero_le _)) (g.keys.2.1 _) (g.owns.1 _ new.1.1) (fun z m e => new.2 z m e.symm) fun a => Or.imp_right fun e => .inl ⟨0, le_rfl, e⟩)
  erw [if_pos k]; rfl
end
variable [Given]
section
open Prob
/-- **The end of a short thread misses a list** that was found without its salt, after any first step. -/
theorem thread_after {W Ω : Type} {pre : RA W} {p} (first : pre.QueryBound p) {a : RA Ω} (quiet : a.QueryBound 0) {set : Ω → Bytes → Ω} (anew : lawOf a = (lawOf a).bind fun ω => (lawOf (drawBytes 32)).map (set ω))
    (d : W → Ω → DA (Thread × List Digest)) {q s} (few : ∀ w ω, Few (d w ω) q fun y => y.1.Fine 1 ∧ y.2.length ≤ s) {E : Hash → W → Set Ω}
    (k : ∀ h w ω salt, salt.length = 32 → set ω salt ∈ E h w → let y := (d w ω).evaluate h; y.1.last h salt ∈ y.2) :
    ∃ g : Hash → ℝ≥0∞, Measurable g ∧ ∫⁻ h, g h ∂law ≤ (3 * (size + p + q + s + 1) : ℕ) * (1 / 2 ^ 256) ∧ ∀ h, expect (pre.run h) (fun w => eventProbability (lawOf a) (E h w)) ≤ g h := by
  let N := size + p + q + s + 1
  let rest (y : Thread × List Digest) : RA Bool := if y.1.Fine 1 ∧ y.2.length ≤ s then (drawBytes 32).bind fun salt => (chained (y.1.1 salt) y.1.2).asExperimentStep.bind fun c => .done (decide (c ∈ y.2)) else .done false
  let all := pre.bind fun w => a.bind fun ω => (d w ω).asExperimentStep
  refine ⟨_, FlashProve.Proof.measurable_run {true} ((Keys.logged all (Given.list.map Prod.fst)).bind fun r => rest r.1), (prob_eq_lrun ..).trans_le ?_, fun h => ?_⟩
  · refine Keys.after (N := size + p + q) (fun r T w n => ?_) _ _ _ (p + (0 + q)) (ManyProofsKit.qb_bind first fun _ => ManyProofsKit.qb_bind quiet fun _ => FewAlg.queryBound (few ..)) within (by simp [size, add_assoc])
    simp only [rest]; split; swap; · exact event_none fun _ m => by cases (PMF.mem_support_pure_iff ..).1 m; nofun
    obtain ⟨⟨one, each, short⟩, small⟩ := ‹_ ∧ _›
    let B : Set Bytes := {salt | ∃ y ∈ r.2, y = r.1.1.1 salt}
    have hit : eventProbability (lawOf (drawBytes 32)) B ≤ N * (1 / 2 ^ 256) := (Keys.some_of (Fits := fun y => {salt | y = r.1.1.1 salt}) (fun y => (Twin.drawBytes_le fun _ u _ v a b => one _ _ a b (u.symm.trans v)).trans_eq (by norm_num)) _).trans
      (mul_le_mul_left (Nat.cast_le.2 (by omega)) _)
    have law n (k : Bytes → RA Bool) : HashCore.ZK.lrun ((drawBytes n).bind k) T = (lawOf (drawBytes n)).bind fun salt => HashCore.ZK.lrun (k salt) T := by rw [Twin.lawOf_drawBytes, PMF.bind_map]; rfl
    rw [law, event_bind]
    refine (Kits.expect_more (g := B.indicator 1) (c := (2 : ℕ) * (N * (1 / 2 ^ 256))) fun salt _ => ?_).trans ((add_le_add_left ((event_eq ..).symm.trans_le hit) _).trans_eq (by simp only [N]; push_cast; ring))
    by_cases c : salt ∈ B; · exact (event_le_one ..).trans (by simp [c])
    exact ((chain_rare (N := N) (by omega) _ _ r.2 T each w (fun m => c ⟨_, m, rfl⟩) (by omega)).trans (mul_le_mul_left (Nat.cast_le.2 (by omega)) _)).trans le_add_self
  rw [Ride.run_bind, show (fun r : _ × _ => (rest r.1).run h) = (fun y => (rest y).run h) ∘ Prod.fst from rfl, ← PMF.bind_map, Keys.logged_run, Ride.run_bind, PMF.bind_bind, event_bind]
  refine expect_mono _ fun w => ?_
  rw [Ride.run_bind, run_quiet h (fun _ _ => false) _ quiet]
  simp only [run_step, PMF.bind_bind, PMF.pure_bind]
  conv_lhs => rw [anew]
  rw [event_bind, event_bind]
  refine expect_mono _ fun ω => ?_
  simp only [rest, if_pos (Keys.few_at (few w ω)), Ride.run_bind, run_step, PMF.pure_bind, run_quiet h (fun _ _ => false) _ (Twin2.drawBytes_quiet 32)]
  exact (event_map' ..).trans_le (le_of_le_of_eq (event_mono _ fun salt u v => by exact decide_eq_true (k h w ω salt (length_of_drawBytes u) v)) (event_map' _ (fun x => decide (((d w ω).evaluate h).1.last h x ∈ ((d w ω).evaluate h).2)) {true}).symm)
theorem own_anew {B : Bond} (two : 2 ≤ B.trees ∧ 2 ≤ B.leaves) : lawOf B.own = (lawOf B.own).bind fun r => (lawOf (drawBytes 32)).map fun s => (r.1, Function.update r.2 (1, 0, 1) s) := by
  rw [Bond.own, drawn_withSalts]; conv_lhs => rw [saltLaw, tableOver_fresh (mem_indices (group := 1) (tree := 0) (place := 1) (by decide) (by omega) two.2), ← saltLaw, if_neg one_ne_zero]
  simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
end
theorem root_hop {K : Stock} {room abort sizes} (good : K.Good room abort sizes) (y) {lists : List (List ℕ)} (inner : ∀ place ∈ lists.flatten, place < K.part.copy.2.leaves) (few : lists.flatten.toFinset.card ≤ room) (q) :
    Under q (rootError abort sizes (q + size)) (fun _ : Unit => K.shown y lists) fun _ => K.shown K.blank lists := by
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
        exact ⟨by simp, by simp only [Compiler.states, this]; exact (Bool.toNat_le _).trans (Nat.le_add_left ..), Nat.zero_le _⟩⟩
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
  rw [rootError, Nat.add_right_comm]
  intro W V
  exact Under.through (c := 2) (Solo.under good fine few ⟨Nat.le_add_right .., Nat.le_add_right .., le_rfl, le_rfl, le_rfl, one_le_two⟩ y K.blank (q + 2)) f
    (fun _ => qb_done (FewAlg.queryBound (few_statement ..)) _) (fun _ => same y) fun _ => same _
variable {B : Bond} {guess moves asks} (good : B.Good guess moves asks)
include good
theorem swap (τ q) : Under q (swapError guess moves asks (q + size)) (B.thin τ false) (B.thin τ true) := by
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
end FlashProve.Compiler.Star.At
