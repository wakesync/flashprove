-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AfterAhead.lean: KL/KitsShared, KitsTree, KitsAhead and KitsSeal under a table of given answers. Inputs that are answered ahead must miss the table. -/
import KL.AfterStar
namespace FlashProve.Compiler.Kits.At
export Star.At (Given table size Below Under prob_eq_lrun prob_quiet prob_mono prob_add prob_union prob_compl prob_le distance_le tree_near root_out into outOf atFirst atLast same_start remembered moved mean held seen mem_seen listed)
theorem avoids_mono {α h} {ok ok' : VerifiableInference.BitString → Prop} (le : ∀ y, ok y → ok' y) : ∀ {a : VerifiableInference.RandomizedOracleAlgorithm α}, Star.Avoids h ok a → Star.Avoids h ok' a
  | .done _, _ => trivial
  | .query .., u => ⟨le _ u.1, avoids_mono le u.2⟩
  | .sample .., u => fun i => avoids_mono le (u i)
end FlashProve.Compiler.Kits.At
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits.At
variable [Star.At.Given]
open VerifiableInference Ride Counted Star
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
open Prob Posting Extending Function
local notation "Batch" => VerifiableInference.Batch
variable {I : Interface} {Out : Type}
section
variable {n : ℕ} {M : Fin n → Type} {N A B : Type} {draw : RA N} {s : ∀ i, Service ((I.also N).moded (M i))} {P : ∀ i, Program ((I.also N).moded (M i)) A B} (told : ∀ i, Batch (M i) → A × B)
variable {u : ∀ i, N → RA (Commitment × I.Published × (s i).State)} {u' : ∀ i, N → RA (Commitment × I.Published × (P i).State)} {turn rate b q p : ℕ} {L : Fin n → ℕ}
  (meet : ∀ ν i, Meet (from' (s i) (shows (u i) ν)) (from'' (P i) (shows (u' i) ν)) turn rate (L i) b) {admits : ∀ i, M i → List ClientRequest → Prop} (quiet : draw.QueryBound 0)
include meet quiet
/-- **Side by side after a common draw**, if each start reads a part that can be drawn anew, and each service hides when it shows the draw. -/
theorem shared {set : Fin n → N → N → N} (law : ∀ j, ((lawOf draw).bind fun κ => (lawOf draw).map (set j · κ)) = lawOf draw) (own : ∀ j ν κ, u j (set j ν κ) = u j κ ∧ u' j (set j ν κ) = u' j κ) {ε : Fin n → ℝ≥0∞}
    (near : ∀ j, ((plainly (s j)).world (draw.bind (shows (u j)))).NearAt (Program.world (from'' (P j) (draw.bind (shows (u' j)))) (told j)) ⟨admits j, b, q + (n + b) * turn, p⟩ (ε j)) :
    Below (together draw s fun i => shows (u i)).world ((programs draw P fun i => shows (u' i)).world (leakOfAll told)) (Limits.all admits b q p) (∑ j, (ε j + b * ((rate * L j : ℕ) * (1 / 2 ^ 256)))) := fun run E => by
  let S ν i := from' (s i) (shows (u i) ν); let Q ν i := from'' (P i) (shows (u' i) ν)
  let V (W : N → World RA ((I.also N).all M)) := expect (lawOf draw) fun ν => Star.At.Chance ((W ν).experiment run.scheduler run.adversary run.batchCount) E
  have up {W W' c} (k : ∀ ν, Below (W ν) (W' ν) (Limits.all admits b q p) c) : V W ≤ V W' + c := by
    simp only [V]; rw [← expect_const (lawOf draw) c, ← expect_add]; exact expect_mono _ fun ν => k ν run E
  have change (j : Fin n) : V (fun ν => around _ j (Star.starts (S ν) (Q ν) told j)) ≤ V (fun ν => around _ j (Star.starts (S ν) (Q ν) told (j + 1))) + ε j := by
    let root ν := rootOf (c := two s P told) (j := j) (sched := run.scheduler) (Star.starts (S ν) (Q ν) told j) run.adversary run.batchCount
    have mean {d : Star.Layer ((I.also N).moded (M j))} {σ} (v : N → RA (Commitment × I.Published × σ)) (f : σ → d.State) (own : ∀ ν κ, v (set j ν κ) = v κ) (a : N → _) (a') :
        let lift' (x : RA (Commitment × (I.also N).Published × σ)) := x.bind fun y => RandomizedOracleAlgorithm.done (y.1, y.2.1, f y.2.2)
        expect (lawOf draw) (fun ν => Star.At.Chance ((lift' (shows v ν)).bind fun y => (root ν y.1 y.2.1).out (d.world (a ν)) run.batchCount y.2.2) E) =
        Star.At.Chance ((lift' (draw.bind (shows v))).bind fun y => (lift draw fun ν => root (set j ν y.2.1.2) y.1 (y.2.1.1, set j ν y.2.1.2)).out (d.world a') run.batchCount y.2.2) E := by
      refine (prob_quiet quiet _ E).symm.trans (MeasureTheory.lintegral_congr fun h => congrArg (eventProbability · E) ?_)
      have e ν (D : Posting.Tree _ (ServiceView ((I.also N).all M))) k s : D.out (d.world (a ν)) k s = D.out (d.world a') k s := out_start (d.world a') (a ν) D k s
      simp only [e, lift_out, Twin2.withValues_of_quiet _ _ quiet, shows, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, run_quiet h (fun _ _ => false) _ quiet]
      refine (congrArg (PMF.bind · _) (law j).symm).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun κ => (PMF.bind_map ..).trans ?_)))
      simp only [comp_def, own]
      exact PMF.bind_comm ..
    have few ν i : (Star.starts (S ν) (Q ν) told j i).QueryBound turn := by
      unfold Star.starts; split
      exacts [qb_done (qb_done (meet ν i).made.1 _) _, qb_done (meet ν i).real.1 _]
    have one := mean (d := plainly (s j)) (u j) id (own j · · |>.1) (shows (u j)) (draw.bind (shows (u j)))
    have two' := mean (d := (P j).layer (told j)) (u' j) (·, []) (own j · · |>.2) (fun ν => (Q ν j).begin (told j)) (Program.begin (from'' (P j) (draw.bind (shows (u' j)))) (told j))
    have unit {α : Type} (x : RA α) : (x.bind fun y => .done y) = x := HashCore.Hide.Twin2.roa_done x
    simp only [id, Prod.mk.eta] at one; erw [unit] at one
    refine le_of_eq_of_le ((congrArg (expect _) (funext fun ν => ?_)).trans one) (le_of_le_of_eq (tree_near (near j) (fun c y => lift draw fun ν => root (set j ν y.2) c (y.1, set j ν y.2)) run.few (fun id x => ?_) E)
      (congrArg (· + _) (two'.symm.trans (congrArg (expect _) (funext fun ν => ?_)))))
    · erw [unit]
      exact (congrFun (root_out (c := two s P told) (d := plainly (s j)) (φ := Sum.inl) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩ _ (Star.starts (S ν) (Q ν) told j) (fun _ _ => rfl) (if_neg (lt_irrefl _)) (fun _ _ _ => rfl) ..) E).symm
    · have k ν v σ c' p' := build_ok (j := j) (two_asks told (meet ν)) run.fits _ run.batchCount v σ [] _ _ _ (run.bounded c' p')
      refine ⟨lift_batches (fun ν => lift_batches (fun _ => (k ν ..).1) _) _, (lift_bounded (fun ν => lift_bounded (fun _ => (k ν ..).2) _ _ (qb_each (few _))) _ _ quiet).mono ?_ le_rfl⟩
      have : run.batchCount * turn ≤ b * turn := Nat.mul_le_mul_right _ run.few
      show q + _ + _ ≤ q + _; rw [Nat.add_mul]; omega
    exact congrFun (root_out (c := two s P told) (d := (P j).layer (told j)) (φ := Sum.inr) (g := Star.starts (S ν) (Q ν) told j) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩ ((Q ν j).begin (told j)) (Star.starts (S ν) (Q ν) told (j + 1))
      (fun i ne => if_congr (by have := mt Fin.ext ne; omega) rfl rfl) (if_pos (Nat.lt_succ_self _)) (fun h y m => let ⟨z, v, e⟩ := mem_map_run m; e ▸ ((meet ν j).start h z v).1) ..) E
  let e (k : ℕ) : ℝ≥0∞ := if lt : k < n then ε ⟨k, lt⟩ + b * ((rate * L ⟨k, lt⟩ : ℕ) * (1 / 2 ^ 256)) else 0
  have hops : ∀ k ≤ n, V (fun ν => (Service.all (S ν)).world) ≤ V (fun ν => joint _ (Star.starts (S ν) (Q ν) told k)) + ∑ i ∈ Finset.range k, e i := fun k => by
    induction k with
    | zero => exact fun _ => up fun ν => atFirst told
    | succ k ih =>
      intro lt
      refine (ih (Nat.le_of_lt lt)).trans ((add_le_add ((up fun ν => into told ⟨k, lt⟩).trans ((add_zero _).trans_le ((change ⟨k, lt⟩).trans (add_le_add (up fun ν => outOf told (meet ν) ⟨k, lt⟩) le_rfl)))) le_rfl).trans_eq ?_)
      rw [Finset.sum_range_succ_comm, show e k = _ from dif_pos lt]; ring
  have all {W : N → World RA ((I.also N).all M)} (W₀ : World RA ((I.also N).all M)) (a : N → _) (same : ∀ ν, W ν = { W₀ with start := a ν }) (first : W₀.start = draw.bind a) :
      Star.At.Chance (W₀.experiment run.scheduler run.adversary run.batchCount) E = V W := by
    obtain rfl := funext same
    refine Eq.trans (congrArg (Star.At.Chance · E) ?_) (prob_quiet quiet _ E)
    simp only [World.experiment, first, steps_start]; exact Ride.assoc ..
  rw [all (W := fun ν => (Service.all (S ν)).world) _ _ (fun _ => rfl) rfl, all (W := fun ν => (Program.all (Q ν)).world (leakOfAll told)) _ _ (fun _ => rfl) (Ride.assoc ..)]
  refine (hops n le_rfl).trans (add_le_add ((up fun ν => atLast told).trans_eq (add_zero _)) ?_)
  rw [Finset.sum_range]; exact (Finset.sum_congr rfl fun i _ => dif_pos i.2).le
end
namespace Cover
open _root_.FlashProve.Compiler.Kits.Cover
variable {P : Type} (w : Cover I P) (c : Star.Layer I)
variable (sched : ServiceView w.face → Option (Batch I.Mode))
variable {w c sched}
/-- **Near worlds stay near.** -/
theorem near {c' : Star.Layer I} {a a' b q p cost ε admits} (near : (c.world a).NearAt (c'.world a') ⟨admits, b, q + cost, p⟩ ε) (few : ∀ y, (w.start y).QueryBound cost) :
    Below ((w.upon c).world (w.begin c a)) ((w.upon c').world (w.begin c' a')) ⟨admits, b, q, p⟩ ε := fun run E => by
  let root x y := lift (w.start y) fun r => w.tree run.scheduler (run.adversary x r.1) run.batchCount { commitment := x, published := r.1 } r.2
  have out (c : Star.Layer I) a : (a.bind fun s => (root s.1 s.2.1).out (c.world a) run.batchCount s.2.2) = ((w.upon c).world (w.begin c a)).experiment run.scheduler run.adversary run.batchCount :=
    Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun s => (Ride.assoc ..).trans ((lift_out ..).trans (congrArg _ (funext fun r => w.tree_out c _ a (w.begin c a) ..))).symm)))
  rw [← out, ← out]
  refine tree_near near root run.few (fun x y => ?_) E
  have u r v σ := tree_ok (w := w) (ok := fun b : Batch I.Mode => admits b.mode (b.members.map Prod.fst)) run.fits _ run.batchCount v σ _ _ _ (run.bounded x r)
  exact ⟨lift_batches (fun _ => (u ..).1) _, lift_bounded (fun _ => (u ..).2) _ _ (few _)⟩
end Cover
/-- More is published. -/
theorem near_also {N : Type} {c c' : Star.Layer I} {a a' limits ε} (near : (c.world a).NearAt (c'.world a') limits ε) {more : I.Published → RA N} (quiet : ∀ y, (more y).QueryBound 0) :
    let W (c : Star.Layer I) (a : RA (Commitment × I.Published × c.State)) := Layer.world (I := I.also N) ⟨c.State, c.laid, c.batch, c.part⟩ (a.bind fun y => (more y.2.1).bind fun ν => .done (y.1, (y.2.1, ν), y.2.2))
    Below (W c a) (W c' a') limits ε := fun run E => by
  let w : Cover I (I.Published × N) := ⟨Unit, fun y => (more y).bind fun ν => .done ((y, ν), ()), fun _ _ => none, fun _ _ => (), fun _ _ => id, fun _ _ => id⟩
  have steps (c : Star.Layer I) u v : ∀ (D : Adversary (I.also N)) k view s, ((w.upon c).world u).steps run.scheduler D k view ((), s) = (Layer.world (I := I.also N) ⟨c.State, c.laid, c.batch, c.part⟩ v).steps run.scheduler D k view s := fun D => by
    induction D with
    | «stop» => exact fun _ _ _ => rfl
    | sample _ _ ih => exact fun _ _ _ => congrArg _ (funext fun _ => ih ..)
    | query x _ ih =>
      intro _ _ s
      show (ask (c.laid s x) x _).bind _ = (ask (c.laid s x) x _).bind _
      cases c.laid s x; exacts [congrArg (RandomizedOracleAlgorithm.query x) (funext fun _ => ih ..), ih ..]
    | askPart _ _ _ ih => exact fun _ _ _ => (Ride.assoc ..).trans (congrArg _ (funext fun ⟨y, _⟩ => by cases y <;> exact ih ..))
    | nextBatch _ ih =>
      rintro (_ | _) view _; · rfl
      simp only [World.steps]; cases run.scheduler view; exacts [rfl, (Ride.assoc ..).trans (congrArg _ (funext fun _ => ih ..))]
  have := Cover.near (w := w) (cost := 0) near (fun y => qb_done (quiet y) _) run E
  have e (c : Star.Layer I) a v : ((w.upon c).world (w.begin c a)).experiment run.scheduler run.adversary run.batchCount = (a.bind fun y => (more y.2.1).bind fun ν => .done (y.1, (y.2.1, ν), y.2.2)).bind fun y =>
      (Layer.world (I := I.also N) ⟨c.State, c.laid, c.batch, c.part⟩ v).steps run.scheduler (run.adversary y.1 y.2.1) run.batchCount { commitment := y.1, published := y.2.1 } y.2.2 := by
    refine (Ride.assoc ..).trans (Eq.trans (congrArg _ (funext fun y => ?_)) (Ride.assoc ..).symm)
    rw [Twin2.withValues_of_quiet _ _ (qb_done (quiet _) _)]
    exact (Ride.assoc ..).trans ((Ride.assoc ..).trans (Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun _ => (steps ..).symm)))))
  rw [e, e] at this; exact this
end FlashProve.Compiler.Kits.At
end
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits.At
variable [Star.At.Given]
open VerifiableInference Ride Counted Star
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
open Function
/-- What isn't opened may change. -/
theorem tree_hop {shape : TreeShape} {lists : List (List ℕ)} {once} (few : ∀ leaves, Few (shape.build leaves) once Any) (inner : ∀ place ∈ lists.flatten, place < shape.leaves) (q) :
    Under (Z := {w : (ℕ → Bytes) × (ℕ → Bytes) // (∀ u ∈ [w.1, w.2], Salted (0, shape, fun place => ([], u place))) ∧ ∀ place ∈ lists.flatten, w.1 place = w.2 place}) q (treeError once (q + size))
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
        simp only [g, List.cons_append, List.nil_append, Compiler.states, this]; have := Bool.toNat_le (false || m ≠ []); simp at this ⊢; omega⟩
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
  exact Star.At.Under.through (c := 0) (Star.At.Solo.under (emptyGood _) fine le_rfl ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, le_rfl, Nat.le_add_left 1 _⟩ false true q) f (fun _ => trivial) (same false) (same true) pre z
end FlashProve.Compiler.Kits.At
end
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits.At
variable [Star.At.Given]
open VerifiableInference Ride Counted Star Prob HashCore HashCore.ZK
open RandomizedOracleAlgorithm (each)
open HashCore.Hide.Twin2.Addr (labLaw)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
local notation "Bytes" => Compiler.Bytes
local notation "Pr" => Star.At.Chance
variable {α W V : Type}
variable (m M : ℕ)
variable {m M}
attribute [local irreducible] box low
theorem laid_ahead [Inhabited α] {labels : Set String} (fit : ∀ l ∈ labels, Ride.Fit l ∧ l ∉ innerLabels) {pre : RA W} {job : W → Fin m → Job α} (named : ∀ w e, (job w e).label ∈ labels) {rest : W → (Fin m → Bytes × α) → RA V}
    {V'} {mid : (Key m → Digest) → RA V'} {E E' p c q Q} (few : pre.QueryBound p ∧ (∀ w e t, Few ((job w e).s.run t [(job w e).a, (job w e).b] []) c Any) ∧ (∀ w y, (rest w y).QueryBound q) ∧ p + (m * (1 + c) + q) ≤ Q) (few' : ∀ L, (mid L).QueryBound Q)
    (avoids : ∀ h ok, Clear labels h ok → Avoids h ok pre) {δ} (unseen : Pr pre {w | ∃ e, table (job w e).first ≠ none} ≤ δ)
    (under : ∀ L h ok, Clear labels h ok → eventProbability ((mid L).run h) E' ≤ expect (pre.run h) fun w => min 1 <| ⨆ (y : Fin m → _) (_ : (fun e => (job w e).first).Injective ∧ ∀ e, (job w e).Laid M L e h (y e)),
      let es := flat fun e => (y e).2; ⨅ _ : ∀ z ∈ es, ¬ ok z.1, eventProbability ((rest w fun e => (y e).1).run (hashWithValues (es.lookup ·) h)) E) : let N := m * (2 * M + 1)
    expect (labLaw (box m M)) (fun L => Pr (mid L) E') ≤ Pr (pre.bind fun w => (each fun e => (job w e).made.asExperimentStep).bind (rest w)) E + ((N * (3 * Q + N + 2 * size) : ℕ) * (1 / 2 ^ 256) + δ) := by
  intro N
  let g w e (κ : List (Bytes × α) → Keyed (Key m) V) := kchain (e, ·) zeros 0 (job w e).label (job w e).stated (krun (e, ·) (κ [·]) (job w e).s 0 [(job w e).a, (job w e).b] [])
  let keyed : Keyed (Key m) V := .lift pre fun w => keach (g w) fun made => .lift (rest w fun e => (made e).headD default) fun v => .done (some v)
  have plain w e κ : (g w e κ).plain = (chain zeros (job w e).label (job w e).stated).asExperimentStep.bind fun t => ((job w e).s.run t [(job w e).a, (job w e).b] []).asExperimentStep.bind fun a => (κ [a]).plain := plain_chain fun _ _ => plain_run ..
  have real : Pr keyed.plain (Keyed.Gives E) ≤ Pr (pre.bind fun w => (each fun e => (job w e).made.asExperimentStep).bind (rest w)) E := prob_mono fun h => by
    simp only [keyed, Keyed.plain_lift, Ride.run_bind, event_eq, expect_bind, Keyed.gives]
    refine expect_mono _ fun w => (keach_plain (h := h) (F := fun p => expect (p.plain.run h) (·.elim 0 (E.indicator 1))) (a := fun e => (job w e).made.asExperimentStep.bind fun a => .done [a]) (fun e κ => ?_) _).trans ?_
    · simp only [plain, Job.made, Ride.run_bind, Ride.run_step, PMF.pure_bind, evaluate_bind, RandomizedOracleAlgorithm.run, expect_pure, le_refl]
    rw [each_map (h := h) (f := fun e => (job w e).made.asExperimentStep) (fun _ a => [a]) fun _ => Ride.run_map .., expect_map]
    refine expect_mono _ fun y => ?_
    rw [Keyed.plain_lift]; erw [Ride.run_map, expect_map]; rfl
  have len : (states m M).length = N := by simp [states, List.length_product, N]
  have bad := labels_apart (states m M) (fun a u => by obtain ⟨e, j, le, rfl⟩ := mem_states.1 u; exact mem_box.1 j le) fun _ => false
  let Y := seen Star.At ++ List.map Prod.snd Star.At.Given.list
  have bad' := union_le (labLaw (box m M)) (states m M ×ˢ Y) (fun z => {L | L z.1 = z.2}) fun z u => label_rare (by obtain ⟨e, j, le, c⟩ := mem_states.1 (List.mem_product.1 u).1; exact c ▸ mem_box.1 j le) (fun _ => z.2) fun _ _ => rfl
  rw [event_eq, List.length_product, len, show Y.length = 2 * size by simp [Y, seen, two_mul]] at bad'
  rw [event_eq, len] at bad
  refine le_trans ?_ ((add_le_add (add_le_add ((Star.At.ahead_le (B := box m M) _ E).trans real) (le_refl (δ + 3 * (Q * (N * (1 / 2 ^ 256))) : ℝ≥0∞))) (add_le_add bad bad')).trans_eq (by push_cast; ring))
  rw [← expect_const (labLaw (box m M)) (δ + _), ← expect_add, ← expect_add, ← expect_add]
  refine expect_mono _ fun L => ?_
  by_cases apart : ∀ a ∈ states m M, (L a ≠ fun _ => false) ∧ ∀ b ∈ states m M, L a = L b → a = b
  swap; · exact (Star.At.prob_le_one ..).trans (by rw [Set.indicator_of_mem (by exact apart)]; exact le_add_left le_self_add)
  by_cases met : ∃ z ∈ states m M ×ˢ Y, L z.1 = z.2; · exact (Star.At.prob_le_one ..).trans (le_add_left (le_add_left (Set.indicator_of_mem (by exact met) 1).ge))
  replace met a (u : a ∈ states m M) (v : L a ∈ Y) : False := met ⟨(a, L a), List.mem_product.2 ⟨u, v⟩, rfl⟩
  refine le_trans ((moved ((states m M).map L) (q := Q) (few' L) (Keyed.run_bound _ _ _ _ _ (qb_mono _ ?_ few.2.2.2)) (qb_mono _ few.1 (le_of_add_le_left few.2.2.2)) (fun u => let ⟨a, u, e⟩ := List.mem_map.1 u; (apart a u).1 e)
    (fun _ _ n u => let ⟨a, u, e⟩ := List.mem_map.1 u; met a u (e ▸ List.mem_append_right _ (List.mem_map_of_mem (f := (·.2)) (listed n)))) fun h off => ?_).trans (add_le_add le_rfl (add_le_add unseen (by rw [List.length_map, len])))) le_self_add
  · rw [Keyed.plain_lift]
    refine ManyProofsKit.qb_bind few.1 fun w => keach_bound (fun e κ p u => ?_) _ fun _ => by rw [Keyed.plain_lift]; exact qb_done (few.2.2.1 ..) _
    rw [plain, Nat.add_assoc]
    exact ManyProofsKit.qb_bind (FewAlg.queryBound (few_chain ..)) fun _ => ManyProofsKit.qb_bind (FewAlg.queryBound (few.2.1 ..)) fun _ => u _
  let ok₀ y := ¬ ((∃ l ∈ labels, ∃ d, y = chainInput zeros l d) ∨ ∃ e, ∃ j ≤ 2 * M, At (L (e, .inl j)) y)
  have zero : digestBytes (fun _ => false) = zeros := congrArg (littleEndian 32) (Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_ofBits])
  have first {label d e j} (le : j ≤ 2 * M) : ¬ At (L (e, .inl j)) (chainInput zeros label d) := fun a => (apart _ (mem_states.2 ⟨e, j, le, rfl⟩)).1 (a.eq (zero ▸ at_chain ..))
  have form {y} (o : ¬ ok₀ y) : ∃ u ∈ [2, 3, 8, 12], ∃ b, y = hashInput u b := by
    obtain ⟨_, -, d, rfl⟩ | ⟨e, j, -, u, m, _, rfl⟩ := not_not.1 o
    exacts [⟨2, by simp, _, rfl⟩, ⟨u, m, _, rfl⟩]
  have use u (m : u < 128 ∧ u ∉ [2, 3, 8, 12]) x : ok₀ (bitsOfBytes (tagged u x)) := by_contra fun o => by
    obtain ⟨v, m', b, e⟩ := form o; exact m.2 ((hashInput_inj m.1 (by simp at m'; omega) e).1 ▸ m')
  have new {y x e j} (le : j ≤ 2 * M) (a : At (h y) x) : ¬ At (L (e, .inl j)) x := fun b => off y (List.mem_map.2 ⟨_, mem_states.2 ⟨e, j, le, rfl⟩, b.eq a⟩)
  have clear : Clear labels h ok₀ := ⟨⟨fun b even => by_contra fun o => let ⟨_, _, _, e⟩ := form o; HashCore.Hide.Twin2.tagged_even even (bitsOfBytes_injective e).symm, fun u m => use u (by simp at m ⊢; omega),
    fun y label m data o => o.elim (fun ⟨l, k, d, u⟩ => (fit l k).2 ((chainInput_inj (length_digestBytes _) length_zeros ((by simp [Ride.Fit, innerLabels]; decide : ∀ a ∈ innerLabels, Ride.Fit a) _ m) (fit l k).1 u).2.1 ▸ m))
      fun ⟨_, j, le, a⟩ => new le (at_chain ..) a,
    fun y u m x o => o.elim (fun ⟨_, _, d, v⟩ => by have := (hashInput_inj (by simp at m; omega) (by norm_num) v).1; simp [this] at m) fun ⟨_, j, le, a⟩ => new le ⟨u, .tail _ m, x, rfl⟩ a⟩,
    fun u m => use u (by simp at m ⊢; omega), fun l d a n o => o.elim (fun ⟨l', k, _, u⟩ => n ((chainInput_inj length_zeros length_zeros a (fit l' k).1 u).2.1 ▸ k)) fun ⟨_, _, le, a⟩ => first le a⟩
  let ok y := ok₀ y ∨ table y ≠ none
  replace clear : Clear labels h ok := ⟨⟨fun _ e => .inl (clear.1.1 _ e), fun _ e _ => .inl (clear.1.2 _ e _), fun _ _ e _ => .inl (clear.1.3 _ _ e _), fun _ _ e _ => .inl (clear.1.4 _ _ e _)⟩, fun _ e _ => .inl (clear.2 _ e _), fun _ _ a b => .inl (clear.3 _ _ a b)⟩
  refine (under L h ok clear).trans ?_
  simp only [event_eq, Keyed.gives]
  refine le_trans ?_ (add_le_add ((low_lift (es := []) (U := fun c => c.1.val < 0) nofun _ (avoids h ok clear)).trans (low_le _ nofun fun _ u => .inr (held.2 u))) le_rfl)
  rw [← expect_add]
  refine expect_mono _ fun w => ?_
  by_cases old : ∃ e, table (job w e).first ≠ none
  · exact (min_le_left ..).trans (le_add_left (Set.indicator_of_mem (by exact old) 1).ge)
  refine le_add_right ((min_le_right ..).trans (iSup₂_le fun y ⟨one, each⟩ => ?_))
  let Own e x := x = (job w e).first ∨ ∃ j ≤ 2 * M, At (L (e, .inl j)) x
  have owns {e x} (o : Own e x) : ¬ ok x := fun n => n.elim (· (o.imp (fun u => ⟨_, named w e, _, u⟩) (⟨e, ·⟩))) fun n => o.elim (fun u => old ⟨e, u ▸ n⟩)
    fun ⟨j, u, a⟩ => met _ (mem_states.2 ⟨e, j, u, rfl⟩) (List.mem_append_left _ (mem_seen (R := Star.At) (fun _ _ _ => Star.At.eq) a n))
  refine le_trans ?_ (keach_low (P := fun _ => True) (fun _ _ => id) (a := fun e => DeterministicOracleAlgorithm.asExperimentStep (.done (some ([(y e).1], (y e).2)))) (I := fun i old => ∀ z ∈ old, ∃ e, e.val < i ∧ Own e z.1) (U := fun i (c : Key m) => c.1.val < i)
    (fun e old before κ G _ le => ?_) [] nofun _ (fun x => if ∃ e, x e = none then 0 else ⨅ _ : ∀ z ∈ (pack x).2, ¬ ok z.1, expect ((rest w fun e => ((pack x).1 e).headD default).run (hashWithValues ((pack x).2.lookup ·) h)) (E.indicator 1))
    (fun x u => if_pos (u.resolve_right fun n => n trivial)) fun x own => ?_)
  · rw [each_sure, expect_pure, if_neg nofun]; rfl
  · obtain ⟨given, shapes, opening, even, regular, short, result, opens, made⟩ := each e
    have far x (u : x ∈ old) : x.1 ≠ (job w e).first ∧ ∀ j ≤ 2 * M, ¬ At (L (e, .inl j)) x.1 := by
      obtain ⟨e', lt, o | ⟨j', v, o⟩⟩ := before x u
      · exact ⟨fun c => lt.ne (congrArg _ (one (o.symm.trans c))), fun j u => o ▸ first u⟩
      · exact ⟨fun c => first v (c ▸ o :), fun j u a => lt.ne (congrArg (·.1.val) ((apart _ (mem_states.2 ⟨e', j', v, rfl⟩)).2 _ (mem_states.2 ⟨e, j, u, rfl⟩) (o.eq a)))⟩
    obtain ⟨a, b⟩ := low_run (B := box m M) (L := L) (ok := ok) (f := E.indicator 1) (old := old) (key := (e, ·)) (Old := fun c => c.1.val < e.val) (Q := fun y => ∃ e' : Fin m, e'.val < e.val + 1 ∧ Own e' y)
      ⟨clear.lets, ⟨Prod.mk_right_injective e, fun _ => lt_irrefl _, mem_box⟩, fun j u j' v c => by simpa using (apart _ (mem_states.2 ⟨e, j, u, rfl⟩)).2 _ (mem_states.2 ⟨e, j', v, rfl⟩) c,
        fun y ⟨e', _, o⟩ => owns o, fun j u y a => ⟨e, Nat.lt_succ_self _, .inr ⟨j, u, a⟩⟩⟩ (κ [·]) _ [] [] [] ⟨0, 0, [], [_]⟩ [] _ 0 _ 0 rfl even regular le_rfl short le_rfl
      (List.forall_mem_cons.2 ⟨⟨⟨e, Nat.lt_succ_self _, .inl rfl⟩, fun j u _ v => absurd v (first u)⟩, fun z u => ⟨(before z u).imp fun _ k => ⟨k.1.trans (Nat.lt_succ_self _), k.2⟩, fun j v _ a => absurd a ((far z u).2 j v)⟩⟩) opens made
    rw [Ride.run_step, expect_pure]
    refine (le _ a).trans ((low_mono (U := fun c => c.1.val < e.val ∨ ∃ z, c = (e, z)) fun c u => u.elim (·.trans (Nat.lt_succ_self _)) fun ⟨_, c⟩ => c ▸ Nat.lt_succ_self _).trans (le_trans (le_of_eq ?_) (b.trans
      (low_mark (U := fun c => c.1.val < e.val) (U' := Used (e, ·) (fun c => c.1.val < e.val) 0 0 0) (k := (e, .inl 0)) (mem_box.1 0 (Nat.zero_le _)) (lt_irrefl _) (owns (.inl rfl)) (fun z u => (far z u).1) fun a => Or.imp_right fun e => .inl ⟨0, le_rfl, e⟩))))
    rw [← result]
  rw [List.append_nil] at own ⊢
  unfold low; refine le_iInf₂ fun _ _ => le_iInf₂ fun _ _ => ?_
  rw [Keyed.run_last, expect_map]
  split; exacts [zero_le, iInf_le_of_le (fun z u => (own z u).elim fun _ o => owns o.2) le_rfl]
end FlashProve.Compiler.Kits.At
end
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits.At
variable [Star.At.Given]
open VerifiableInference Ride Counted Star Prob HashCore HashCore.ZK
open RandomizedOracleAlgorithm (each)
open HashCore.Hide.Twin2.Addr (labLaw)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
local notation "Pr" => Star.At.Chance
variable {α β W V V' : Type} {h : Hash} {ok : BitString → Prop} {labels : Set String}
attribute [local irreducible] low in
theorem marks {k} {pre : RA W} {x : W → Fin k → BitString} (off : ∀ w j, ¬ ok (x w j)) (avoids : ∀ h, Avoids h ok pre) {rest : W → (Fin k → Digest) → RA V} {mid : (Fin k → Digest) → RA V'} {E E' c δ} (unseen : ∀ h, eventProbability (pre.run h) {w | ∃ j, table (x w j) ≠ none} ≤ δ)
    (under : ∀ L h, eventProbability ((mid L).run h) E' ≤ expect (pre.run h) (fun w => if (x w).Injective then eventProbability ((rest w L).run (hashWithValues ((flat fun j => [(x w j, L j)]).lookup ·) h)) E else 0) + c) :
    expect (labLaw Finset.univ) (fun L => Pr (mid L) E') ≤ Pr (pre.bind fun w => (each fun j => .query (x w j) .done).bind (rest w)) E + (δ + c) := by
  let keyed : Keyed (Fin k) V := .lift pre fun w => keach (fun j κ => .mark j (x w j) fun d => κ [d]) fun made => .lift (rest w fun e => (made e).headD default) fun v => .done (some v)
  refine le_trans ?_ (add_le_add ((Star.At.ahead_le (B := Finset.univ) keyed E).trans (prob_mono fun h => ?_)) le_rfl); swap
  · simp only [keyed, Keyed.plain_lift, Ride.run_bind, event_eq, expect_bind, Keyed.gives]
    refine expect_mono _ fun w => (keach_plain (h := h) (F := fun p => expect (p.plain.run h) (·.elim 0 (E.indicator 1))) (a := fun j => .query (x w j) fun a => .done [a]) (fun e κ => ?_) _).trans ?_
    · exact (expect_pure ..).ge
    rw [each_map (h := h) (f := fun j => .query (x w j) .done) (g := fun j => .query (x w j) fun a => .done [a]) (fun _ a => [a]) fun _ => Eq.symm (PMF.pure_map ..), expect_map]
    refine expect_mono _ fun y => ?_
    rw [Keyed.plain_lift]; erw [Ride.run_map, expect_map]; rfl
  rw [← expect_const (labLaw (Finset.univ : Finset (Fin k))) (δ + c), ← expect_add]
  refine expect_mono _ fun L => prob_le fun h => (under L h).trans ((add_le_add (le_trans ?_ (add_le_add le_rfl (unseen h))) le_rfl).trans_eq (add_assoc ..))
  simp only [event_eq, Keyed.gives]
  refine le_trans ?_ (add_le_add ((low_lift (ok := fun y => ok y ∨ table y ≠ none) (es := []) (U := fun c => c.val < 0) nofun _ (avoids_mono (fun _ => .inl) (avoids h))).trans (low_le _ nofun fun _ u => .inr (held.2 u))) le_rfl)
  rw [← expect_add]
  refine expect_mono _ fun w => ?_
  split; swap; · exact zero_le
  rename_i one
  by_cases old : ∃ j, table (x w j) ≠ none
  · exact ((event_eq ..).symm.trans_le (event_le_one ..)).trans (le_add_left (Set.indicator_of_mem (by exact old) 1).ge)
  refine le_add_right ?_
  refine le_trans ?_ (keach_low (P := fun _ => True) (fun _ _ => id) (a := fun j => DeterministicOracleAlgorithm.asExperimentStep (.done (some ([L j], [(x w j, L j)])))) (I := fun i old => ∀ z ∈ old, ∃ e, e.val < i ∧ z.1 = x w e) (U := fun i (c : Fin k) => c.val < i)
    (fun e _ before κ G _ le => ?_) [] nofun _ (fun y => if ∃ e, y e = none then 0 else expect ((rest w fun e => ((pack y).1 e).headD default).run (hashWithValues ((pack y).2.lookup ·) h)) (E.indicator 1))
    (fun x u => if_pos (u.resolve_right fun n => n trivial)) fun x own => ?_)
  · rw [each_sure, expect_pure, if_neg nofun]; rfl
  · rw [Ride.run_step, expect_pure]
    exact (le (_, [_]) (List.forall_mem_cons.2 ⟨⟨e, Nat.lt_succ_self _, rfl⟩, fun z u => (before z u).imp fun _ k => ⟨k.1.trans (Nat.lt_succ_self _), k.2⟩⟩)).trans (low_mark (Finset.mem_univ _) (lt_irrefl _) (·.elim (off w e) fun n => old ⟨e, n⟩)
      (fun z u c => let ⟨_, lt, o⟩ := before z u; lt.ne (congrArg _ (one (o.symm.trans c)))) fun a u => u.elim (·.trans (Nat.lt_succ_self _)) (· ▸ Nat.lt_succ_self _))
  rw [List.append_nil]
  unfold low; refine le_iInf₂ fun _ _ => le_iInf₂ fun _ _ => ?_
  rw [Keyed.run_last, expect_map]
  split; exacts [zero_le, le_rfl]
end FlashProve.Compiler.Kits.At
end
